#!/usr/bin/env python3
"""
Deterministic generator and verifier for all 15 direct balanced binary MOFS(2q; q, q) witnesses
with k = q^2 across odd prime powers q in {3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37, 41}.
Zero external dependencies (Python 3.10+ standard library only).

  - q = 1 (mod 4): Base-field Quartic Reflection construction over F_q alone
      * Anisotropic norm N(x, y) = x^2 + c*x*y + d*y^2 over F_q
      * No quadratic extension field F_{q^2} and no primitive roots
      * Direct fourth root i0 = d^((q - 1) / 4), giving i0^2 = -1 and W(0, 1) = +i0
      * Nonzero discriminant c with chi(c^2 - 4d) = -1 (guaranteed by f(x) = x + d/x)
  - q = 3 (mod 4): Deterministic Singer-orbit certificates for
      q in {3, 7, 11, 19, 23, 27, 31}, verified algebraically prior to serialization.

Usage:
  python3 verification/generate_all.py [--out-dir witnesses] [q1 q2 ...]
  python3 verification/generate_all.py --verify [--out-dir witnesses] [q1 q2 ...]
  python3 verification/generate_all.py --selftest
"""

import csv
import hashlib
from itertools import product
import json
from math import isqrt
from pathlib import Path
import sys
import tempfile
import time


ALL_15_ORDERS = [3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37, 41]

# Deterministic irreducible reduction polynomials for non-prime odd prime powers:
# x^r = sum_{i=0}^{r-1} red[i] * x^i (mod p).
KNOWN_REDUCTIONS = {
    9: [2, 0],       # x^2 + 1 over F_3   => x^2 = 2
    25: [3, 0],      # x^2 + 2 over F_5   => x^2 = 3
    27: [2, 1, 0],   # x^3 - x + 1 over F_3 => x^3 = 2 + x
}

# Deterministic Singer-orbit certificates for q = 3 (mod 4):
# q -> (A, B, seed_str, signed_one_based_rotations, [r0, r1, c0, c1])
# where g^2 = A + B*g in the chosen field presentation and seed_str encodes x + 1 in {'0','1','2'}.
Q3_CERTIFICATES = {
    3:  (1, 1, "2122",                             [1, 2, 3, 4],    [0, 3, 1, 2]),
    7:  (2, 2, "02012121",                         [1, 2, 3, 4],    [2, 1, 6, 7]),
    11: (3, 1, "110001100111",                     [1, -2, 3, -4],  [0, 9, 10, 4]),
    19: (4, 4, "20011111222120211111",             [1, 2, 3, 4],    [5, 8, 13, 10]),
    23: (2, 5, "001121110110111112201011",         [1, 2, 4, 3],    [13, 21, 15, 14]),
    27: (6, 5, "1111010211210210011011000211",     [1, 2, 3, 4],    [19, 6, 5, 1]),
    31: (7, 1, "12010201001111111221111201102111", [1, 2, 3, 4],    [8, 3, 2, 6]),
}


def _require(condition: bool, message: str) -> None:
    """Always-on invariant check that remains active under python3 -O."""
    if not condition:
        raise ValueError(message)


def _require_int(
    value,
    name: str,
    *,
    min_value: int | None = None,
    max_value: int | None = None,
) -> int:
    """Validate that value is an exact non-boolean int within optional bounds."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(
            f"{name} must be a non-boolean int, got {type(value).__name__}: {value!r}"
        )
    if min_value is not None and value < min_value:
        raise ValueError(f"{name} must be >= {min_value}, got {value}")
    if max_value is not None and value > max_value:
        raise ValueError(f"{name} must be <= {max_value}, got {value}")
    return value


def _reject_json_constant(token: str):
    """Reject non-finite JSON constants (NaN, Infinity, -Infinity)."""
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def loads_strict_json(raw: str):
    """Parse a JSON string strictly, rejecting NaN, Infinity, and -Infinity."""
    _require(isinstance(raw, str), f"JSON payload must be str, got {type(raw).__name__}")
    return json.loads(raw, parse_constant=_reject_json_constant)


def load_strict_json(path: Path):
    """Read and parse a UTF-8 JSON file strictly, rejecting non-finite constants."""
    with open(Path(path), "r", encoding="utf-8") as fh:
        return json.load(fh, parse_constant=_reject_json_constant)


def _parse_cli_int(token: str, name: str) -> int:
    """Parse a strict base-10 integer CLI token (no floats, NaN/Inf, or underscores)."""
    _require(isinstance(token, str) and len(token) > 0, f"{name} must be a non-empty string")
    body = token[1:] if token[0] in ("+", "-") else token
    _require(len(body) > 0 and body.isascii() and body.isdigit(), f"invalid integer for {name}: {token!r}")
    return int(token, 10)


def is_prime(n: int) -> bool:
    n = _require_int(n, "n")
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_power_factors(q: int):
    """Return (p, r) if q = p^r is a prime power, else None."""
    q = _require_int(q, "q")
    if q < 2:
        return None
    for p in range(2, isqrt(q) + 1):
        if q % p == 0:
            r = 0
            m = q
            while m % p == 0:
                m //= p
                r += 1
            return (p, r) if m == 1 else None
    return (q, 1)


def find_irreducible_poly(p: int, r: int) -> list[int]:
    """Find deterministic monic irreducible polynomial of degree r over F_p via Rabin test."""
    p = _require_int(p, "p", min_value=2)
    _require(is_prime(p), f"p={p} must be prime")
    r = _require_int(r, "r", min_value=1)
    if r == 1:
        return [0]

    def poly_mul(a, b, mod_poly):
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    res[i + j] = (res[i + j] + x * y) % p
        for k in range(len(res) - 1, r - 1, -1):
            ck = res[k]
            if ck:
                for i in range(r):
                    res[k - r + i] = (res[k - r + i] + ck * mod_poly[i]) % p
        return res[:r]

    def poly_pow_x(exp, mod_poly):
        res = [1] + [0] * (r - 1)
        base = [0, 1] + [0] * (r - 2)
        while exp > 0:
            if exp & 1:
                res = poly_mul(res, base, mod_poly)
            base = poly_mul(base, base, mod_poly)
            exp >>= 1
        return res

    def poly_gcd(a, b):
        while any(b):
            while a and a[-1] == 0:
                a.pop()
            while b and b[-1] == 0:
                b.pop()
            if not b:
                break
            if len(a) < len(b):
                a, b = b, a
                continue
            inv_lead = pow(b[-1], p - 2, p)
            shift = len(a) - len(b)
            factor = (a[-1] * inv_lead) % p
            for i in range(len(b)):
                a[i + shift] = (a[i + shift] - factor * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
        return a

    prime_divs = [l for l in range(2, r + 1) if r % l == 0 and is_prime(l)]
    for coeffs in product(range(p), repeat=r):
        if coeffs[0] == 0:
            continue
        mod_poly = list(coeffs)
        f_poly = [(-c) % p for c in coeffs] + [1]
        if poly_pow_x(p**r, mod_poly) != [0, 1] + [0] * (r - 2):
            continue
        ok = True
        for l in prime_divs:
            xl = poly_pow_x(p ** (r // l), mod_poly)
            xl[1] = (xl[1] - 1) % p
            if len(poly_gcd(list(f_poly), xl)) > 1:
                ok = False
                break
        if ok:
            return mod_poly
    raise RuntimeError(f"No irreducible polynomial found for F_{p}^{r}")


class FiniteField:
    """Exact finite field F_q of odd prime-power order q = p^r."""

    def __init__(self, q: int):
        q = _require_int(q, "q", min_value=3)
        fac = prime_power_factors(q)
        _require(fac is not None and q % 2 == 1, f"q={q} is not an odd prime power")
        self.q = q
        self.p, self.r = fac
        self.el = list(range(q))
        p, r = self.p, self.r

        if r == 1:
            self.add = [[(i + j) % p for j in range(p)] for i in range(p)]
            self.neg = [(-i) % p for i in range(p)]
            self.sub = [[(i - j) % p for j in range(p)] for i in range(p)]
            self.mul = [[(i * j) % p for j in range(p)] for i in range(p)]
            self.inv = [None] + [pow(i, p - 2, p) for i in range(1, p)]
        else:
            red = KNOWN_REDUCTIONS.get(q)
            if red is None:
                red = find_irreducible_poly(p, r)
            _require(len(red) == r, f"reduction polynomial for F_{q} must have degree {r}")
            for idx_c, c_val in enumerate(red):
                _require_int(c_val, f"red[{idx_c}]", min_value=0, max_value=p - 1)
            coeff = [[(a // (p**i)) % p for i in range(r)] for a in range(q)]

            def pack(c):
                return sum((c[i] % p) * (p**i) for i in range(r))

            def mul_el(a, b):
                c = [0] * (2 * r - 1)
                ca, cb = coeff[a], coeff[b]
                for i, x in enumerate(ca):
                    if x:
                        for j, y in enumerate(cb):
                            c[i + j] += x * y
                for k in range(2 * r - 2, r - 1, -1):
                    ck = c[k] % p
                    if ck:
                        for i in range(r):
                            c[k - r + i] += ck * red[i]
                return pack(c[:r])

            self.add = [[pack([x + y for x, y in zip(u, v)]) for v in coeff] for u in coeff]
            self.neg = [row.index(0) for row in self.add]
            self.sub = [[self.add[i][self.neg[j]] for j in range(q)] for i in range(q)]
            self.mul = [[mul_el(i, j) for j in range(q)] for i in range(q)]
            self.inv = [None] + [self.mul[i].index(1) for i in range(1, q)]

        for a in range(1, q):
            inv_a = self.inv[a]
            _require(
                inv_a is not None and self.mul[a][inv_a] == 1,
                f"multiplicative inverse check failed for a={a} in F_{q}",
            )

        squares = {self.mul[i][i] for i in range(q)}
        self.chi = [0 if i == 0 else (1 if i in squares else -1) for i in range(q)]
        # Projective lines PG(1, q): index t in 0..q-1 -> (1, t), index q -> (0, 1)
        self.lines = [(1, t) for t in range(q)] + [(0, 1)]
        # Determinant conference matrix C[j, k] = chi(det(v_k, v_j))
        self.C = [[self.chi[self.det(v, w)] for v in self.lines] for w in self.lines]

    def det(self, v, w) -> int:
        return self.sub[self.mul[v[0]][w[1]]][self.mul[v[1]][w[0]]]

    def pow(self, a: int, e: int) -> int:
        a = _require_int(a, "a", min_value=0, max_value=self.q - 1)
        e = _require_int(e, "e", min_value=0)
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul[res][base]
            base = self.mul[base][base]
            e >>= 1
        return res

    def transform(self, vec: list[int]) -> list[int]:
        _require(
            isinstance(vec, (list, tuple)) and len(vec) == self.q + 1,
            f"transform input must have length {self.q + 1}",
        )
        for idx, x_j in enumerate(vec):
            _require_int(x_j, f"vec[{idx}]")
        return [sum(c_ij * x_j for c_ij, x_j in zip(row, vec)) for row in self.C]


def quartic_reflection(F: FiniteField):
    """
    Base-field Quartic Reflection construction for any prime power q = 1 (mod 4).
    Uses only base-field F_q arithmetic, no primitive roots, and i0 = d^((q - 1) / 4).
    Returns (a, x, dirs, metadata).
    """
    _require(isinstance(F, FiniteField), "F must be a FiniteField instance")
    q = F.q
    _require(q % 4 == 1, f"quartic_reflection requires q = 1 (mod 4), got q={q}")

    neg1 = F.neg[1]
    four = F.add[F.add[1][1]][F.add[1][1]]

    # 1. Deterministic nonsquare d in F_q^*
    d = next(a for a in range(1, q) if F.chi[a] == -1)

    # 2. Deterministic nonzero c in F_q with c^2 - 4d nonsquare (guaranteed by f(x) = x + d/x)
    c = next(
        a for a in range(1, q)
        if F.chi[F.sub[F.mul[a][a]][F.mul[four][d]]] == -1
    )

    # 3. Direct fourth root i0 = d^((q - 1) / 4): automatically i0^2 = -1 and W(0, 1) = +i0
    exp4 = (q - 1) // 4
    i0 = F.pow(d, exp4)
    neg_i0 = F.neg[i0]
    _require(F.mul[i0][i0] == neg1, f"fourth root check failed: i0^2 != -1 in F_{q}")
    _require(
        len({1, neg1, i0, neg_i0}) == 4,
        f"fourth roots {{1, -1, i0, -i0}} not distinct in F_{q}",
    )

    def norm(z) -> int:
        x, y = z
        return F.add[F.add[F.mul[x][x]][F.mul[F.mul[c][x]][y]]][F.mul[d][F.mul[y][y]]]

    decode_map = {1: (0, 1), neg1: (0, -1), i0: (1, 1), neg_i0: (1, -1)}

    def W_decoded(z):
        nv = norm(z)
        _require(nv != 0, f"anisotropic norm vanished on {z} in F_{q}")
        val = F.pow(nv, exp4)
        _require(val in decode_map, f"unexpected quartic character value {val} in F_{q}")
        return decode_map[val]

    orig_dec = [W_decoded(z) for z in F.lines]
    refl_dec = [W_decoded((x, F.neg[y])) for x, y in F.lines]

    _require(
        orig_dec[0] == (0, 1) and refl_dec[0] == (0, 1),
        f"direction 0 decoding mismatch in F_{q}",
    )
    _require(
        orig_dec[q] == (1, 1) and refl_dec[q] == (1, 1),
        f"direction infinity decoding mismatch in F_{q}",
    )

    # 4. Deterministic swapped pair (t, -t) with color(1, t) = 0 and color(1, -t) = 1
    t_idx = next(k for k in range(1, q) if orig_dec[k][0] == 0 and refl_dec[k][0] == 1)
    u_t = orig_dec[t_idx][1]
    v_t = refl_dec[t_idx][1]
    alpha = [1, -u_t * v_t]

    # 5. Four blocks [U0, U1, V0, V1]
    x_blk = [[0] * (q + 1) for _ in range(4)]
    groups = {(j, k, h): [] for j in (0, 1) for k in (0, 1) for h in (1, -1)}
    for idx in range(q + 1):
        j, u = orig_dec[idx]
        k, v = refl_dec[idx]
        s = alpha[j] * u
        sp = alpha[k] * v
        x_blk[j][idx] = s
        x_blk[2 + k][idx] = sp
        h = -s * sp
        groups[(j, k, h)].append(idx)

    # 6. Closed-form sign-balancing assignment across the 8 (j, k, h) cells
    diag = [1, 1] if (len(groups[(0, 1, 1)]) % 2 == 1) else [1, -1]
    a_blk = [[0] * (q + 1) for _ in range(4)]
    for (j, k, h), subset in groups.items():
        if j == k:
            target = diag[j] if h == -1 else 0
        elif h == 1:
            target = 1 + (diag[k] - diag[j]) // 2
        else:
            target = -(diag[j] + diag[k]) // 2
        N = len(subset)
        _require(
            abs(target) <= N and (N + target) % 2 == 0,
            f"sign-balancing infeasible for cell ({j},{k},{h}) in F_{q}: N={N}, target={target}",
        )
        num_pos = (N + target) // 2
        for pos_i, idx in enumerate(subset):
            e = 1 if pos_i < num_pos else -1
            a_blk[1 - j][idx] = e
            a_blk[3 - k][idx] = h * e

    # Reorder into 2x2 block matrix [[U0, V0], [V1, U1]] = [0, 2, 3, 1]
    order = [0, 2, 3, 1]
    a_ord = [a_blk[m] for m in order]
    x_ord = [x_blk[m] for m in order]
    dirs = [0, q, t_idx, F.neg[t_idx]]

    b0 = F.transform(x_ord[0])
    b3 = F.transform(x_ord[3])
    A_val = b0[0]
    B_val = alpha[1] * b3[0]
    _require(
        A_val * A_val + B_val * B_val == q,
        f"norm sum-of-squares identity failed in F_{q}: {A_val}^2 + {B_val}^2 != {q}",
    )

    meta = {
        "method": "quartic_reflection",
        "d": d,
        "c": c,
        "i0": i0,
        "t_idx": t_idx,
        "neg_t_idx": F.neg[t_idx],
        "alpha1": alpha[1],
        "A": A_val,
        "B": B_val,
        "orig_dec": orig_dec,
        "refl_dec": refl_dec,
        "groups": groups,
        "diag": diag,
    }
    return a_ord, x_ord, dirs, meta


def q3_certificate(F: FiniteField):
    """Reconstruct deterministic Singer-orbit certificate for q = 3 (mod 4)."""
    _require(isinstance(F, FiniteField), "F must be a FiniteField instance")
    q = F.q
    _require(q % 4 == 3, f"q3_certificate requires q = 3 (mod 4), got q={q}")
    _require(q in Q3_CERTIFICATES, f"No q = 3 (mod 4) certificate stored for q={q}")
    A_c, B_c, seed_str, order, dirs = Q3_CERTIFICATES[q]
    m = (q + 1) // 4
    _require(
        isinstance(seed_str, str) and len(seed_str) == q + 1,
        f"certificate seed_str length mismatch for q={q}: got {len(seed_str)}, expected {q + 1}",
    )
    _require(
        all(ch in ("0", "1", "2") for ch in seed_str),
        f"certificate seed_str contains invalid symbol for q={q}",
    )
    _require(len(order) == 4 and len(dirs) == 4, f"certificate rotation/dir length mismatch for q={q}")

    index = {}
    x_val, y_val = 1, 0
    for j in range(q + 1):
        slope = F.mul[y_val][F.inv[x_val]] if x_val else q
        index[slope] = (j, F.chi[x_val or y_val])
        x_val, y_val = F.mul[A_c][y_val], F.add[x_val][F.mul[B_c][y_val]]
    _require(
        len(index) == q + 1,
        f"Singer orbit did not cover PG(1, {q}): covered {len(index)} of {q + 1}",
    )

    own_dirs = [
        {dirs[0], dirs[2]},
        {dirs[0], dirs[3]},
        {dirs[1], dirs[2]},
        {dirs[1], dirs[3]},
    ]

    a_ord, x_ord = [], []
    for h_i, rot in enumerate(order):
        shift = m * (abs(rot) - 1)
        row = []
        for k in range(q + 1):
            j, sign = index[k]
            sign *= (-1 if rot < 0 else 1) * (-1 if j < shift else 1)
            row.append(sign * (int(seed_str[j - shift]) - 1))
        x_ord.append(row)
        zeros = [k for k, val in enumerate(row) if val == 0]
        pos = sorted(zeros, key=lambda r: (r not in own_dirs[h_i], index[r][0]))[
            : (len(zeros) + 1) // 2
        ]
        pos_set = set(pos)
        a_ord.append([1 if k in pos_set else (-1 if row[k] == 0 else 0) for k in range(q + 1)])

    meta = {
        "method": "singer_orbit_certificate",
        "A_poly": A_c,
        "B_poly": B_c,
        "rotations": order,
    }
    return a_ord, x_ord, dirs, meta


def verify_algebraic_criteria(F: FiniteField, a, x, dirs) -> list[list[int]]:
    """Exact algebraic verification of all five translation criteria before serialization."""
    _require(isinstance(F, FiniteField), "F must be a FiniteField instance")
    q = F.q
    _require(isinstance(a, (list, tuple)) and len(a) == 4, "a must have 4 block vectors")
    _require(isinstance(x, (list, tuple)) and len(x) == 4, "x must have 4 block vectors")
    _require(isinstance(dirs, (list, tuple)) and len(dirs) == 4, "4 directions required")
    checked_dirs = [
        _require_int(d_val, f"dirs[{idx}]", min_value=0, max_value=q)
        for idx, d_val in enumerate(dirs)
    ]
    _require(len(set(checked_dirs)) == 4, "4 directions must be distinct")

    for h in range(4):
        _require(
            isinstance(a[h], (list, tuple)) and len(a[h]) == q + 1,
            f"a[{h}] must have length {q + 1}",
        )
        _require(
            isinstance(x[h], (list, tuple)) and len(x[h]) == q + 1,
            f"x[{h}] must have length {q + 1}",
        )
        for j in range(q + 1):
            a_hj = _require_int(a[h][j], f"a[{h}][{j}]", min_value=-1, max_value=1)
            x_hj = _require_int(x[h][j], f"x[{h}][{j}]", min_value=-1, max_value=1)
            _require(
                a_hj * a_hj + x_hj * x_hj == 1,
                f"support complementarity failed at h={h}, j={j}: a={a_hj}, x={x_hj}",
            )
        _require(sum(a[h]) == 1, f"sum(a[{h}]) = {sum(a[h])} != 1")

    b = [F.transform(xv) for xv in x]

    for j in range(q + 1):
        _require(
            sum(b[h][j] * b[h][j] for h in range(4))
            == q * sum(x[h][j] * x[h][j] for h in range(4)),
            f"Energy balance failed at j={j}",
        )
        if q % 4 == 1:
            _require(
                sum(a[h][j] * b[h][j] for h in range(4)) == 0,
                f"Cross-term failed at j={j}",
            )

    for d_dir, (r, s) in zip(checked_dirs, [(0, 1), (2, 3), (0, 2), (1, 3)]):
        _require(a[r][d_dir] == a[s][d_dir], f"a mismatch on pair ({r},{s}) at dir {d_dir}")
        _require(b[r][d_dir] == b[s][d_dir], f"b mismatch on pair ({r},{s}) at dir {d_dir}")
    return b


def build_seed_square(F: FiniteField, a, x, dirs):
    """Build the 2q x 2q binary seed square after algebraic verification."""
    verify_algebraic_criteria(F, a, x, dirs)
    q = F.q
    n = 2 * q
    seed_mat = [[None] * n for _ in range(n)]

    def projections(v):
        return [F.det(v, F.lines[j]) for j in dirs]

    for k, (u, w) in enumerate(F.lines):
        for t in range(int(k != 0), q):
            v = (F.mul[t][u], F.mul[t][w])
            c = projections(v)
            for h in range(4):
                i, j = divmod(h, 2)
                g_val = a[h][k] + F.chi[t] * x[h][k] if t else 1
                bit = (1 + ((-1) ** (i + j)) * g_val) // 2
                seed_mat[q * i + c[i]][q * j + c[2 + j]] = bit

    _require(len(seed_mat) == n, f"seed square row count {len(seed_mat)} != {n}")
    col_sums = [0] * n
    for r_idx, row in enumerate(seed_mat):
        _require(len(row) == n, f"seed square row {r_idx} width {len(row)} != {n}")
        row_sum = 0
        for c_idx, cell in enumerate(row):
            cell_val = _require_int(cell, f"seed_mat[{r_idx}][{c_idx}]", min_value=0, max_value=1)
            row_sum += cell_val
            col_sums[c_idx] += cell_val
        _require(row_sum == q, f"seed square row {r_idx} unbalanced: sum={row_sum}, expected {q}")
    for c_idx, c_sum in enumerate(col_sums):
        _require(c_sum == q, f"seed square col {c_idx} unbalanced: sum={c_sum}, expected {q}")
    return seed_mat, projections


def write_witness(F: FiniteField, a, x, dirs, out_path: Path) -> str:
    """Write all k = q^2 translated binary squares of order 2q and return SHA-256 hex digest."""
    out_path = Path(out_path)
    q = F.q
    seed_mat, projections = build_seed_square(F, a, x, dirs)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    hasher = hashlib.sha256()
    with open(out_path, "wb") as out:
        for ux in F.el:
            for uy in F.el:
                shifts = projections((ux, uy))
                idx = [[q * (i % 2) + t for t in F.add[s]] for i, s in enumerate(shifts)]
                row_order = idx[0] + idx[1]
                col_order = idx[2] + idx[3]
                chunk_lines = []
                for r in row_order:
                    srow = seed_mat[r]
                    chunk_lines.append("".join("1" if srow[c] else "0" for c in col_order))
                payload = ("\n".join(chunk_lines) + "\n").encode("ascii")
                out.write(payload)
                hasher.update(payload)
    return hasher.hexdigest()


def generate_order(q: int, out_dir: Path):
    """Generate and algebraically verify witness for prime power q."""
    q = _require_int(q, "q", min_value=3)
    out_dir = Path(out_dir)
    t0 = time.time()
    F = FiniteField(q)
    if q % 4 == 1:
        a, x, dirs, meta = quartic_reflection(F)
    else:
        a, x, dirs, meta = q3_certificate(F)
    fname = f"mofs_q{q}_n{2 * q}_k{q * q}.txt"
    out_path = out_dir / fname
    sha256_hex = write_witness(F, a, x, dirs, out_path)
    elapsed = time.time() - t0
    return out_path, sha256_hex, meta, elapsed


def verify_witness_file(
    path: Path,
    q: int,
    *,
    expected_sha256: str | None = None,
    check_orthogonality: bool = True,
) -> dict:
    """
    Independently verify a serialized binary MOFS(2q; q, q) witness file:
    exact dimensions, LF-terminated binary lines, row/column balance, distinctness,
    and all k*(k-1)/2 pairwise orthogonality joint counts (00, 01, 10, 11) == q^2.
    """
    path = Path(path)
    q = _require_int(q, "q", min_value=3)
    fac = prime_power_factors(q)
    _require(fac is not None and q % 2 == 1, f"q={q} is not an odd prime power")
    _require(path.is_file(), f"witness file does not exist: {path}")

    n = 2 * q
    k = q * q
    lam = q
    cells = n * n
    target = lam * lam
    two_target = 2 * target
    expected_lines = n * k
    expected_pairs = k * (k - 1) // 2

    data = path.read_bytes()
    sha256_hex = hashlib.sha256(data).hexdigest()
    if expected_sha256 is not None:
        _require(
            isinstance(expected_sha256, str)
            and len(expected_sha256) == 64
            and all(ch in "0123456789abcdefABCDEF" for ch in expected_sha256),
            f"invalid expected_sha256: {expected_sha256!r}",
        )
        _require(
            sha256_hex == expected_sha256.lower(),
            f"SHA-256 mismatch for {path.name}: got {sha256_hex}, expected {expected_sha256.lower()}",
        )

    _require(b"\r" not in data, f"CR byte found in {path.name}; expected LF line endings")
    _require(data.endswith(b"\n"), f"missing trailing LF newline in {path.name}")
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError as exc:
        raise ValueError(f"non-ASCII byte in {path.name}: {exc}") from exc

    lines = text.split("\n")[:-1]
    _require(
        len(lines) == expected_lines,
        f"expected {expected_lines} lines in {path.name}, got {len(lines)}",
    )

    bits: list[int] = []
    for sq_idx in range(k):
        col_ones = [0] * n
        sq_rows = lines[sq_idx * n : (sq_idx + 1) * n]
        for r_idx, row in enumerate(sq_rows):
            _require(
                len(row) == n,
                f"square {sq_idx} row {r_idx} bad width {len(row)} (expected {n})",
            )
            row_ones = row.count("1")
            row_zeros = row.count("0")
            _require(
                row_ones + row_zeros == n,
                f"square {sq_idx} row {r_idx} contains invalid non-binary character",
            )
            _require(
                row_ones == lam and row_zeros == lam,
                f"square {sq_idx} row {r_idx} unbalanced: ones={row_ones}, zeros={row_zeros}, expected {lam}",
            )
            pos = row.find("1")
            while pos != -1:
                col_ones[pos] += 1
                pos = row.find("1", pos + 1)

        for c_idx, c_cnt in enumerate(col_ones):
            _require(
                c_cnt == lam,
                f"square {sq_idx} col {c_idx} unbalanced: ones={c_cnt}, expected {lam}",
            )

        sq_int = int("".join(sq_rows), 2)
        _require(
            sq_int.bit_count() == two_target,
            f"square {sq_idx} total ones {sq_int.bit_count()} != {two_target}",
        )
        bits.append(sq_int)

    pairs_checked = 0
    if check_orthogonality:
        for i in range(k):
            ai = bits[i]
            for j in range(i + 1, k):
                aj = bits[j]
                _require(ai != aj, f"duplicate square pair ({i}, {j}) in {path.name}")
                c11 = (ai & aj).bit_count()
                c10 = two_target - c11
                c01 = two_target - c11
                c00 = cells - two_target - two_target + c11
                _require(
                    c00 == target and c01 == target and c10 == target and c11 == target,
                    f"orthogonality failed for pair ({i}, {j}) in {path.name}: "
                    f"counts=({c00},{c01},{c10},{c11}), expected {target}",
                )
                pairs_checked += 1
        _require(
            pairs_checked == expected_pairs,
            f"checked {pairs_checked} pairs in {path.name}, expected {expected_pairs}",
        )

    return {
        "q": q,
        "n": n,
        "k": k,
        "pairs": pairs_checked if check_orthogonality else expected_pairs,
        "target": target,
        "sha256": sha256_hex,
    }


def verify_orders(orders: list[int], witness_dir: Path, *, check_orthogonality: bool = True) -> dict:
    """
    Regenerate witnesses into a temporary directory (never modifying witness_dir),
    verify byte-for-byte identity against witness_dir, check MANIFEST.csv if present,
    and run full structural + pairwise orthogonality verification.
    """
    witness_dir = Path(witness_dir)
    _require(witness_dir.is_dir(), f"witness directory does not exist: {witness_dir}")
    _require(len(orders) > 0, "at least one order must be specified")

    manifest_rows: dict[int, dict[str, str]] = {}
    manifest_path = witness_dir / "MANIFEST.csv"
    has_manifest = manifest_path.is_file()
    if has_manifest:
        required_cols = ("q", "n", "k", "unordered_pairs", "method", "filename", "sha256")
        with open(manifest_path, "r", encoding="utf-8", newline="") as fh:
            reader = csv.DictReader(fh)
            _require(
                reader.fieldnames is not None
                and len(reader.fieldnames) == len(set(reader.fieldnames))
                and all(col in reader.fieldnames for col in required_cols),
                f"MANIFEST.csv header must contain each required column exactly once: {reader.fieldnames!r}",
            )
            for row_idx, row in enumerate(reader, 2):
                _require(None not in row, f"MANIFEST.csv line {row_idx} has extra unnamed columns")
                for col in required_cols:
                    _require(row.get(col) is not None, f"MANIFEST.csv line {row_idx} missing column {col}")
                q_row = _parse_cli_int(row["q"], "MANIFEST.csv q")
                pf_row = prime_power_factors(q_row)
                _require(
                    pf_row is not None and pf_row[0] % 2 == 1,
                    f"MANIFEST.csv line {row_idx} has non-odd prime power q={q_row}",
                )
                _require(q_row not in manifest_rows, f"MANIFEST.csv duplicate row for q={q_row} at line {row_idx}")
                manifest_rows[q_row] = row
        for q in orders:
            _require(q in manifest_rows, f"MANIFEST.csv missing required entry for q={q}")

    total_pairs = 0
    results = []
    with tempfile.TemporaryDirectory() as tmp_dir:
        tmp_path = Path(tmp_dir)
        for q in orders:
            t0 = time.time()
            gen_path, gen_sha, meta, _ = generate_order(q, tmp_path)
            target_path = witness_dir / gen_path.name
            _require(target_path.is_file(), f"missing tracked witness file: {target_path}")
            _require(
                gen_path.read_bytes() == target_path.read_bytes(),
                f"byte-identity mismatch between regenerated and tracked {gen_path.name}",
            )
            res = verify_witness_file(
                target_path,
                q,
                expected_sha256=gen_sha,
                check_orthogonality=check_orthogonality,
            )
            if has_manifest:
                _require(q in manifest_rows, f"MANIFEST.csv missing required entry for q={q}")
                mrow = manifest_rows[q]
                _require(_parse_cli_int(mrow["n"], "manifest n") == 2 * q, f"MANIFEST n mismatch for q={q}")
                _require(_parse_cli_int(mrow["k"], "manifest k") == q * q, f"MANIFEST k mismatch for q={q}")
                _require(
                    _parse_cli_int(mrow["unordered_pairs"], "manifest unordered_pairs") == res["pairs"],
                    f"MANIFEST unordered_pairs mismatch for q={q}",
                )
                _require(mrow["method"] == meta["method"], f"MANIFEST method mismatch for q={q}")
                _require(mrow["filename"] == gen_path.name, f"MANIFEST filename mismatch for q={q}")
                _require(mrow["sha256"] == gen_sha, f"MANIFEST sha256 mismatch for q={q}")
            dt = time.time() - t0
            total_pairs += res["pairs"]
            results.append(res)
            print(
                f"[VERIFY PASS q={q:2d} n={2*q:2d} k={q*q:4d} pairs={res['pairs']:7d}] "
                f"method={meta['method']} dt={dt:.2f}s sha256={gen_sha}"
            )
    print(f"Verified {len(orders)} witnesses (total unordered pairs: {total_pairs:,}).")
    return {"orders": len(orders), "total_pairs": total_pairs, "results": results}


def _expect_failure(label: str, fn, exc_types=(ValueError,)) -> None:
    """Verify that a negative-control call raises one of exc_types (active under -O)."""
    try:
        fn()
    except exc_types:
        return
    raise RuntimeError(f"Negative control did not fail as expected: {label}")


def run_selftest() -> dict:
    """
    Run -O-safe self-tests covering always-on invariants, strict JSON parsing,
    input validation, algebraic criterion corruption probes, and witness corruption probes.
    """
    checks = 0

    # 1. Always-on _require under -O
    _expect_failure("_require(False) must raise under -O", lambda: _require(False, "boom"))
    checks += 1

    # 2. Strict JSON parsing rejecting NaN / Infinity / -Infinity
    parsed_ok = loads_strict_json('{"q": 5, "n": 10, "k": 25}')
    _require(parsed_ok == {"q": 5, "n": 10, "k": 25}, "valid JSON parse mismatch")
    checks += 1
    for bad_json in ("NaN", "Infinity", "-Infinity", '{"x": NaN}', '[1, Infinity]', '{"x": -Infinity}'):
        _expect_failure(f"strict JSON rejects {bad_json}", lambda s=bad_json: loads_strict_json(s))
        checks += 1
    _expect_failure("strict JSON rejects non-str", lambda: loads_strict_json(123))
    checks += 1

    # 3. Strict non-boolean integer / prime-power / modulus validation
    bad_ints = [True, False, float("nan"), float("inf"), float("-inf"), 5.0, 5.5, "5", None]
    for bad in bad_ints:
        _expect_failure(f"is_prime rejects {bad!r}", lambda v=bad: is_prime(v))
        _expect_failure(f"prime_power_factors rejects {bad!r}", lambda v=bad: prime_power_factors(v))
        _expect_failure(f"FiniteField rejects {bad!r}", lambda v=bad: FiniteField(v))
        checks += 3

    for bad_q in (-5, 0, 1, 2, 4, 6, 8, 10, 12, 15, 21):
        _expect_failure(f"FiniteField rejects non-odd-prime-power q={bad_q}", lambda v=bad_q: FiniteField(v))
        checks += 1

    _expect_failure("find_irreducible_poly rejects bool p", lambda: find_irreducible_poly(True, 2))
    _expect_failure("find_irreducible_poly rejects composite p", lambda: find_irreducible_poly(4, 2))
    _expect_failure("find_irreducible_poly rejects r=0", lambda: find_irreducible_poly(3, 0))
    _expect_failure("find_irreducible_poly rejects bool r", lambda: find_irreducible_poly(3, False))
    checks += 4

    F5 = FiniteField(5)
    F7 = FiniteField(7)
    _expect_failure("FiniteField.pow rejects bool a", lambda: F5.pow(True, 2))
    _expect_failure("FiniteField.pow rejects bool e", lambda: F5.pow(2, True))
    _expect_failure("FiniteField.pow rejects negative e", lambda: F5.pow(2, -1))
    _expect_failure("FiniteField.pow rejects out-of-range a", lambda: F5.pow(5, 1))
    _expect_failure("FiniteField.transform rejects wrong len", lambda: F5.transform([1, 0]))
    _expect_failure("FiniteField.transform rejects bool entry", lambda: F5.transform([True, 0, 0, 0, 0, 0]))
    _expect_failure("quartic_reflection rejects q=3 mod 4", lambda: quartic_reflection(F7))
    _expect_failure("q3_certificate rejects q=1 mod 4", lambda: q3_certificate(F5))
    _expect_failure("q3_certificate rejects unsupported q=43", lambda: q3_certificate(FiniteField(43)))
    checks += 9

    # 4. Algebraic criteria corruption probes
    a5, x5, dirs5, _ = quartic_reflection(F5)
    verify_algebraic_criteria(F5, a5, x5, dirs5)
    checks += 1

    # 4a. Bool entry in a / x
    a_bool = [list(row) for row in a5]
    idx_one = a_bool[0].index(1)
    a_bool[0][idx_one] = True
    _expect_failure("verify_algebraic_criteria rejects bool in a", lambda: verify_algebraic_criteria(F5, a_bool, x5, dirs5))
    checks += 1

    x_bool = [list(row) for row in x5]
    idx_xone = x_bool[0].index(1)
    x_bool[0][idx_xone] = True
    _expect_failure("verify_algebraic_criteria rejects bool in x", lambda: verify_algebraic_criteria(F5, a5, x_bool, dirs5))
    checks += 1

    # 4b. Duplicate direction / out-of-range direction
    _expect_failure(
        "verify_algebraic_criteria rejects duplicate dirs",
        lambda: verify_algebraic_criteria(F5, a5, x5, [dirs5[0], dirs5[0], dirs5[2], dirs5[3]]),
    )
    _expect_failure(
        "verify_algebraic_criteria rejects out-of-range dir",
        lambda: verify_algebraic_criteria(F5, a5, x5, [dirs5[0], dirs5[1], dirs5[2], 6]),
    )
    checks += 2

    # 4c. Corrupted sum(a[0])
    a_bad_sum = [list(row) for row in a5]
    a_bad_sum[0][idx_one] = -1
    _expect_failure(
        "verify_algebraic_criteria rejects corrupted sum(a[h])",
        lambda: verify_algebraic_criteria(F5, a_bad_sum, x5, dirs5),
    )
    checks += 1

    # 4d. Corrupted energy balance (flip sign of one x entry)
    x_bad = [list(row) for row in x5]
    x_bad[0][idx_xone] = -1
    _expect_failure(
        "verify_algebraic_criteria rejects energy/margin corruption in x",
        lambda: verify_algebraic_criteria(F5, a5, x_bad, dirs5),
    )
    checks += 1

    # 4e. Corrupted cross-term / margin match (swap +1 and -1 in a[0] preserving sum(a[0]) == 1)
    a_swap = [list(row) for row in a5]
    idx_pos = a_swap[0].index(1)
    idx_neg = a_swap[0].index(-1)
    a_swap[0][idx_pos], a_swap[0][idx_neg] = -1, 1
    _expect_failure(
        "verify_algebraic_criteria rejects swapped signs in a[0]",
        lambda: verify_algebraic_criteria(F5, a_swap, x5, dirs5),
    )
    checks += 1

    # 5. Witness file generation and corruption probes inside a temporary directory
    with tempfile.TemporaryDirectory() as tmp_dir:
        tmp = Path(tmp_dir)

        # Positive checks across q = 3 (mod 4), q = 5 (prime 1 mod 4), q = 9 (prime power 1 mod 4)
        for q_ok in (3, 5, 9):
            w_path, w_sha, _, _ = generate_order(q_ok, tmp)
            res = verify_witness_file(w_path, q_ok, expected_sha256=w_sha, check_orthogonality=True)
            _require(res["pairs"] == (q_ok * q_ok) * (q_ok * q_ok - 1) // 2, f"pair count mismatch for q={q_ok}")
            checks += 1

        # Also test strict JSON file loading inside temp dir
        bad_json_file = tmp / "bad.json"
        bad_json_file.write_text('{"value": NaN}\n', encoding="utf-8")
        _expect_failure("load_strict_json rejects NaN file", lambda: load_strict_json(bad_json_file))
        checks += 1

        # Corruption probes on a copy of q=5 witness
        base_path = tmp / "mofs_q5_n10_k25.txt"
        base_bytes = base_path.read_bytes()
        base_lines = base_bytes.decode("ascii").split("\n")[:-1]
        base_sha = hashlib.sha256(base_bytes).hexdigest()

        # 5a. Wrong expected SHA-256
        wrong_sha = ("0" if base_sha[0] != "0" else "1") + base_sha[1:]
        _expect_failure(
            "verify_witness_file rejects wrong SHA-256",
            lambda: verify_witness_file(base_path, 5, expected_sha256=wrong_sha),
        )
        checks += 1

        # 5b. Single bit flip (breaks row/col balance)
        p_flip = tmp / "corrupt_flip.txt"
        flip_lines = list(base_lines)
        flip_lines[0] = ("1" if flip_lines[0][0] == "0" else "0") + flip_lines[0][1:]
        p_flip.write_text("\n".join(flip_lines) + "\n", encoding="ascii")
        _expect_failure("verify_witness_file rejects single bit flip", lambda: verify_witness_file(p_flip, 5))
        checks += 1

        # 5c. Balanced 2x2 submatrix swap inside square 0 (preserves row/col sums, breaks orthogonality)
        p_ortho = tmp / "corrupt_ortho.txt"
        ortho_lines = list(base_lines)
        sq0 = [list(r) for r in ortho_lines[:10]]
        swapped = False
        for r1 in range(10):
            for r2 in range(r1 + 1, 10):
                for c1 in range(10):
                    for c2 in range(c1 + 1, 10):
                        if (
                            sq0[r1][c1] == sq0[r2][c2]
                            and sq0[r1][c2] == sq0[r2][c1]
                            and sq0[r1][c1] != sq0[r1][c2]
                        ):
                            sq0[r1][c1], sq0[r1][c2] = sq0[r1][c2], sq0[r1][c1]
                            sq0[r2][c1], sq0[r2][c2] = sq0[r2][c2], sq0[r2][c1]
                            swapped = True
                            break
                    if swapped:
                        break
                if swapped:
                    break
            if swapped:
                break
        _require(swapped, "failed to find 2x2 alternating submatrix for orthogonality corruption probe")
        ortho_lines[:10] = ["".join(r) for r in sq0]
        p_ortho.write_text("\n".join(ortho_lines) + "\n", encoding="ascii")
        _expect_failure(
            "verify_witness_file rejects balanced 2x2 orthogonality corruption",
            lambda: verify_witness_file(p_ortho, 5),
        )
        checks += 1

        # 5d. Duplicate square (copy square 0 over square 1)
        p_dup = tmp / "corrupt_dup.txt"
        dup_lines = list(base_lines)
        dup_lines[10:20] = dup_lines[0:10]
        p_dup.write_text("\n".join(dup_lines) + "\n", encoding="ascii")
        _expect_failure("verify_witness_file rejects duplicate square", lambda: verify_witness_file(p_dup, 5))
        checks += 1

        # 5e. Truncated line count
        p_trunc = tmp / "corrupt_trunc.txt"
        p_trunc.write_text("\n".join(base_lines[:-1]) + "\n", encoding="ascii")
        _expect_failure("verify_witness_file rejects truncated file", lambda: verify_witness_file(p_trunc, 5))
        checks += 1

        # 5f. Extra line
        p_extra = tmp / "corrupt_extra.txt"
        p_extra.write_text("\n".join(base_lines + [base_lines[0]]) + "\n", encoding="ascii")
        _expect_failure("verify_witness_file rejects extra line", lambda: verify_witness_file(p_extra, 5))
        checks += 1

        # 5g. Bad row width
        p_width = tmp / "corrupt_width.txt"
        width_lines = list(base_lines)
        width_lines[0] = width_lines[0][:-1]
        p_width.write_text("\n".join(width_lines) + "\n", encoding="ascii")
        _expect_failure("verify_witness_file rejects wrong row width", lambda: verify_witness_file(p_width, 5))
        checks += 1

        # 5h. Invalid non-binary character
        p_char = tmp / "corrupt_char.txt"
        char_lines = list(base_lines)
        char_lines[0] = "2" + char_lines[0][1:]
        p_char.write_text("\n".join(char_lines) + "\n", encoding="ascii")
        _expect_failure("verify_witness_file rejects invalid character", lambda: verify_witness_file(p_char, 5))
        checks += 1

        # 5i. Missing trailing newline
        p_nolf = tmp / "corrupt_nolf.txt"
        p_nolf.write_bytes(base_bytes[:-1])
        _expect_failure("verify_witness_file rejects missing trailing LF", lambda: verify_witness_file(p_nolf, 5))
        checks += 1

        # 5j. Invalid q parameter passed to verify_witness_file
        _expect_failure("verify_witness_file rejects bool q", lambda: verify_witness_file(base_path, True))
        _expect_failure("verify_witness_file rejects composite q=15", lambda: verify_witness_file(base_path, 15))
        _expect_failure("verify_witness_file rejects wrong q=3 for q=5 file", lambda: verify_witness_file(base_path, 3))
        checks += 3

        # 5k. MANIFEST.csv corruption probes (changed order key, deleted row, conflicting duplicate row)
        manifest_header = "q,n,k,unordered_pairs,method,filename,sha256\n"
        valid_m_row = f"5,10,25,300,quartic_reflection,{base_path.name},{base_sha}\n"
        m_dir = tmp / "manifest_probe"
        m_dir.mkdir()
        (m_dir / base_path.name).write_bytes(base_bytes)

        # Changed order key 5 -> 8
        (m_dir / "MANIFEST.csv").write_text(
            manifest_header + f"8,10,25,300,quartic_reflection,{base_path.name},{base_sha}\n",
            encoding="utf-8",
        )
        _expect_failure("verify_orders rejects MANIFEST changed order key", lambda: verify_orders([5], m_dir))
        checks += 1

        # Deleted requested order row
        (m_dir / "MANIFEST.csv").write_text(manifest_header, encoding="utf-8")
        _expect_failure("verify_orders rejects MANIFEST missing requested row", lambda: verify_orders([5], m_dir))
        checks += 1

        # Conflicting duplicate row before valid row
        bad_sha = ("0" if base_sha[0] != "0" else "1") + base_sha[1:]
        (m_dir / "MANIFEST.csv").write_text(
            manifest_header
            + f"5,10,25,300,quartic_reflection,{base_path.name},{bad_sha}\n"
            + valid_m_row,
            encoding="utf-8",
        )
        _expect_failure("verify_orders rejects MANIFEST duplicate q row", lambda: verify_orders([5], m_dir))
        checks += 1

        # Conflicting duplicate header column q,q
        (m_dir / "MANIFEST.csv").write_text(
            "q," + manifest_header + f"8,5,10,25,300,quartic_reflection,{base_path.name},{base_sha}\n",
            encoding="utf-8",
        )
        _expect_failure("verify_orders rejects MANIFEST duplicate q header", lambda: verify_orders([5], m_dir))
        checks += 1

        # Composite non-prime-power q=15 raises clean ValueError
        (m_dir / "MANIFEST.csv").write_text(
            manifest_header + f"15,10,25,300,quartic_reflection,{base_path.name},{base_sha}\n",
            encoding="utf-8",
        )
        _expect_failure("verify_orders rejects MANIFEST composite q=15", lambda: verify_orders([5], m_dir))
        checks += 1

    print(f"SELFTEST PASS: {checks} positive and negative controls passed (__debug__={__debug__}).")
    return {"checks": checks, "debug": __debug__}


def main() -> None:
    args = sys.argv[1:]
    repo_root = Path(__file__).resolve().parent.parent
    out_dir = repo_root / "witnesses"
    orders = []
    verify_mode = False
    selftest_mode = False
    i = 0
    while i < len(args):
        tok = args[i]
        if tok == "--out-dir":
            _require(i + 1 < len(args), "--out-dir requires a path argument")
            out_dir = Path(args[i + 1])
            i += 2
        elif tok in ("--verify", "--check"):
            verify_mode = True
            i += 1
        elif tok == "--selftest":
            selftest_mode = True
            i += 1
        elif tok.startswith("-"):
            raise ValueError(f"Unknown option: {tok!r}")
        else:
            orders.append(_parse_cli_int(tok, "order"))
            i += 1

    if selftest_mode:
        run_selftest()
        if not verify_mode and not orders:
            return

    if not orders:
        orders = list(ALL_15_ORDERS)

    if verify_mode:
        verify_orders(orders, out_dir, check_orthogonality=True)
        return

    total_pairs = 0
    for q in orders:
        out_path, sha_hex, meta, t_gen = generate_order(q, out_dir)
        pairs = (q * q) * (q * q - 1) // 2
        total_pairs += pairs
        print(
            f"[q={q:2d} n={2*q:2d} k={q*q:4d} pairs={pairs:7d}] "
            f"method={meta['method']} gen={t_gen:.2f}s sha256={sha_hex}"
        )
    print(f"Generated {len(orders)} witnesses (total unordered pairs: {total_pairs:,}).")


if __name__ == "__main__":
    main()
