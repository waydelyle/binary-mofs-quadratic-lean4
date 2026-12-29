#!/usr/bin/env python3
"""
Deterministic generator for all 15 direct balanced binary MOFS(2q; q, q) witnesses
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
"""

import hashlib
from itertools import product
from math import isqrt
from pathlib import Path
import sys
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


def is_prime(n: int) -> bool:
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
        fac = prime_power_factors(q)
        if fac is None or q % 2 == 0:
            raise ValueError(f"q={q} is not an odd prime power")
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
            assert self.mul[a][self.inv[a]] == 1

        squares = {self.mul[i][i] for i in range(q)}
        self.chi = [0 if i == 0 else (1 if i in squares else -1) for i in range(q)]
        # Projective lines PG(1, q): index t in 0..q-1 -> (1, t), index q -> (0, 1)
        self.lines = [(1, t) for t in range(q)] + [(0, 1)]
        # Determinant conference matrix C[j, k] = chi(det(v_k, v_j))
        self.C = [[self.chi[self.det(v, w)] for v in self.lines] for w in self.lines]

    def det(self, v, w) -> int:
        return self.sub[self.mul[v[0]][w[1]]][self.mul[v[1]][w[0]]]

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul[res][base]
            base = self.mul[base][base]
            e >>= 1
        return res

    def transform(self, vec: list[int]) -> list[int]:
        return [sum(c_ij * x_j for c_ij, x_j in zip(row, vec)) for row in self.C]


def quartic_reflection(F: FiniteField):
    """
    Base-field Quartic Reflection construction for any prime power q = 1 (mod 4).
    Uses only base-field F_q arithmetic, no primitive roots, and i0 = d^((q - 1) / 4).
    Returns (a, x, dirs, metadata).
    """
    q = F.q
    if q % 4 != 1:
        raise ValueError(f"quartic_reflection requires q = 1 (mod 4), got q={q}")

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
    assert F.mul[i0][i0] == neg1
    assert len({1, neg1, i0, neg_i0}) == 4

    def norm(z) -> int:
        x, y = z
        return F.add[F.add[F.mul[x][x]][F.mul[F.mul[c][x]][y]]][F.mul[d][F.mul[y][y]]]

    decode_map = {1: (0, 1), neg1: (0, -1), i0: (1, 1), neg_i0: (1, -1)}

    def W_decoded(z):
        nv = norm(z)
        assert nv != 0
        val = F.pow(nv, exp4)
        return decode_map[val]

    orig_dec = [W_decoded(z) for z in F.lines]
    refl_dec = [W_decoded((x, F.neg[y])) for x, y in F.lines]

    assert orig_dec[0] == (0, 1) and refl_dec[0] == (0, 1)
    assert orig_dec[q] == (1, 1) and refl_dec[q] == (1, 1)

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
        assert abs(target) <= N and (N + target) % 2 == 0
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
    assert A_val * A_val + B_val * B_val == q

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
    q = F.q
    if q not in Q3_CERTIFICATES:
        raise ValueError(f"No q = 3 (mod 4) certificate stored for q={q}")
    A_c, B_c, seed_str, order, dirs = Q3_CERTIFICATES[q]
    m = (q + 1) // 4
    assert len(seed_str) == q + 1

    index = {}
    x_val, y_val = 1, 0
    for j in range(q + 1):
        slope = F.mul[y_val][F.inv[x_val]] if x_val else q
        index[slope] = (j, F.chi[x_val or y_val])
        x_val, y_val = F.mul[A_c][y_val], F.add[x_val][F.mul[B_c][y_val]]
    assert len(index) == q + 1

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
    q = F.q
    b = [F.transform(xv) for xv in x]
    assert len(dirs) == 4 and len(set(dirs)) == 4, "4 directions must be distinct"
    for h in range(4):
        assert sum(a[h]) == 1, f"sum(a[{h}]) = {sum(a[h])} != 1"
    for j in range(q + 1):
        for h in range(4):
            assert a[h][j] in (-1, 0, 1) and x[h][j] in (-1, 0, 1)
            assert a[h][j] * a[h][j] + x[h][j] * x[h][j] == 1
        assert sum(b[h][j] * b[h][j] for h in range(4)) == q * sum(
            x[h][j] * x[h][j] for h in range(4)
        ), f"Energy balance failed at j={j}"
        if q % 4 == 1:
            assert sum(a[h][j] * b[h][j] for h in range(4)) == 0, (
                f"Cross-term failed at j={j}"
            )
    for d_dir, (r, s) in zip(dirs, [(0, 1), (2, 3), (0, 2), (1, 3)]):
        assert a[r][d_dir] == a[s][d_dir], f"a mismatch on pair ({r},{s}) at dir {d_dir}"
        assert b[r][d_dir] == b[s][d_dir], f"b mismatch on pair ({r},{s}) at dir {d_dir}"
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

    assert all(cell in (0, 1) for row in seed_mat for cell in row)
    return seed_mat, projections


def write_witness(F: FiniteField, a, x, dirs, out_path: Path) -> str:
    """Write all k = q^2 translated binary squares of order 2q and return SHA-256 hex digest."""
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


def main() -> None:
    args = sys.argv[1:]
    repo_root = Path(__file__).resolve().parent.parent
    out_dir = repo_root / "witnesses"
    orders = []
    i = 0
    while i < len(args):
        if args[i] == "--out-dir" and i + 1 < len(args):
            out_dir = Path(args[i + 1])
            i += 2
        else:
            orders.append(int(args[i]))
            i += 1
    if not orders:
        orders = ALL_15_ORDERS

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
