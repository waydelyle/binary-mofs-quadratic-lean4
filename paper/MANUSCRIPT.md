# Infinite Quadratic Families and Uniform Lower Bounds for Binary Mutually Orthogonal Frequency Squares of Order 2 Modulo 4

**Author:** Wayde Lyle (Independent, Isle of Man)

---

## Abstract

Let $F(n) = F(n; n/2, n/2)$ denote the maximum number of mutually orthogonal binary frequency squares (MOFS) of even order $n$ with equal symbol frequencies. While classical Hadamard constructions (Federer, 1977; de Launey, 1987; Laywine and Mullen, 1998, 2001) resolve orders $n \equiv 0 \pmod 4$ up to complete sets $F(n) = (n - 1)^2$ whenever a Hadamard matrix of order $n$ exists, the singly even progression $n \equiv 2 \pmod 4$ has resisted general quadratic lower bounds. Prior explicit peer-reviewed results stood at $F(6) = 17$ and the uniform floor $F(n) \ge 17$ for all $n \equiv 2 \pmod 4$, $n \ge 6$ (Britz, Cavenagh, Mammoliti, and Wanless, 2020, Theorem 25; Bodkin and Wanless, 2024, Theorem 6.2) together with the linear prime-order family $F(2p) \ge p - 1$ for odd primes $p$ (Rahim and Cavenagh, 2023) and the border-implied bounds derived by combining them (e.g., $F(50), F(54) \ge 22$ via $p = 23$ and Britz et al., Lemma 22 and Theorem 23). Among public non-peer-reviewed disclosures, Nyam-Osor (October 2026, DOI `10.5281/zenodo.23615150`) reported the upper bound $(n - 2)^2 + 1$, `12fn/open-math-progress` (commit `4247efc7`, December 20, 2026) released a Lean 4 + Mathlib proof of $39$ binary MOFS at order $10$ and orders $10 + 4b$, and our own predecessor release `waydelyle/binary-mofs-order-2mod4-169` (`v1.0.0`, DOI `10.5281/zenodo.25771098`, published 2026-12-29 22:13 UTC) introduced the four-block translation and margin-matching method for finite instances along with direct witnesses for $q \in \{5, 7, 9, 11, 13\}$ ($k = 25, 49, 81, 121, 169$) and the floor $F(n) \ge 169$ ($n \ge 38$).

Building on the classical $4\text{-}\{q^2; q(q-1)/2; q(q-2)\}$ supplementary difference set (4-SDS), quartic-character, and radial-Legendre framework of Xia and Liu (1991, 1996), Xia, Xia, Seberry, and Zuo (2005), Leung, Ma, and Schmidt (2006; preprint 2005), Xia, Xia, and Seberry (2007), and T. Xia, Zuo, M. Xia, and Seberry (2023), and extending the finite-instance four-block translation and margin-matching method of our predecessor release `doi:10.5281/zenodo.25771098`, this release provides (a) the general pure-integer Radon-sum proof of the SDS-to-MOFS $2 \times 2$ block translation and 4-direction margin-matching reduction (Theorem 2.2), (b) an explicit base-field quartic reflection proof satisfying all five conditions for every prime power $q \equiv 1 \pmod 4$ without searching over block certificates, and (c) a Lean 4.36.0 + Mathlib formalization of the infinite quadratic family and uniform lower bounds. Together with elementary and analytic checkerboard border-padding arguments (extending Britz et al., 2020, Theorem 23 and Corollary 24), we establish four main results:

1. **Quartic Reflection Theorem (Theorem 3.1):** For every odd prime power $q \equiv 1 \pmod 4$,
   $$F(2q; q, q) \ge q^2.$$
   The construction avoids any search over block certificates (requiring only deterministic base-field parameter selection for $d, c, t$ and a parity branch on cell counts), uses only base-field arithmetic over $\mathbb{F}_q$ via an anisotropic norm $N(x, y) = x^2 + cxy + dy^2$ and direct fourth root $i_0 = d^{(q-1)/4}$ (avoiding quadratic field extensions and primitive roots), and proves orthogonality via integer Radon line sums.
2. **Elementary Near-Quadratic and Universal $n/2$ Bounds (Theorem 4.3):** Using zero prime number theory and zero analytic number theory, a binary digit-clearing border decomposition proves that for every positive odd integer $r$ (every $n = 2r \equiv 2 \pmod 4$, $n \ge 2$),
   $$F(2r; r, r) \ge \max\!\left(r,\; \left\lfloor \frac{r^2}{25 + 10\lfloor \log_2 r \rfloor} \right\rfloor\right).$$
   In particular, $F(n) \ge n/2$ holds for all $n \equiv 2 \pmod 4$ ($n \ge 2$) and $F(n) = \Omega(n^2 / \log n)$ holds unconditionally by an elementary constructive algorithm.
3. **Uniform Quadratic Asymptotic Theorem (Theorem 5.1):** Combining Theorem 3.1 on prime squares $q = p^2 \equiv 1 \pmod 4$ with unified doubled conference matrices of order $2(p_i + 1)$ and the Matomaki-Maynard-Shao (2017) theorem on sums of three almost-equal primes yields
   $$\liminf_{\substack{n \to \infty \\ n \equiv 2 \pmod 4}} \frac{F(n; n/2, n/2)}{n^2} \ge \frac{1}{16}.$$
   The deterministic 3-prime padding reduction is formalized in Lean 4, while the Prime Number Theorem and Matomaki-Maynard-Shao (2017) remain on paper.
4. **Verified Witness Suite (9 New Direct World Records $q = 17..41$), Explicit Uniform Floors, Strict Maximality, and Lean 4.36.0 Formalization (Theorems 6.1 and 7.1):** We provide a deterministic generator and exact C++20 verifier covering 15 direct $k = q^2$ binary MOFS witnesses across $q \in \{3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37, 41\}$ totaling $3{,}895{,}752$ verified unordered pairs: the small illustrative companion witness at $q = 3$ ($k = 9 < 17 = F(6)$), the 5 baseline witnesses from our prior `v1.0.0` release ($q = 5..13$, up to $k = 169$), and **9 genuinely new direct world-record witnesses** ($q \in \{17, 19, 23, 25, 27, 29, 31, 37, 41\}$), led by $F(82; 41, 41) \ge 1{,}681$ ($1{,}412{,}040$ verified pairs; $9.95\times$ the `v1.0.0` direct maximum and $42.0\times$ the prior peer-reviewed bound $40$, while $q = 25$ and $q = 27$ reach $28.4\times$ and $33.1\times$ the best implied peer-reviewed lower bound $22$). We prove uniform constant floors $F(n) \ge 841$ for all $n \equiv 2 \pmod 4$, $n \ge 82$ (theorem-only) and $F(n) \ge 961$ for all $n \equiv 2 \pmod 4$, $n \ge 90$ (using the kernel-verified $q = 31$ seed). As a direct specialization, integer-Bessel alternative proof, and Lean 4 formalization of Britz et al. (2020, Theorem 4) and Jedwab and Popatia (2020, *JCMCC* 116, Theorem 13), we establish that every $q^2$-translation family of binary MOFS$(2q; q, q)$ is strictly inclusion-maximal. All finite-field, border-padding, elementary asymptotic, constant-floor, deterministic 3-prime reduction, and maximality theorems are formalized in Lean 4.36.0 + Mathlib (320 declarations audited, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`; PNT, Matomaki-Maynard-Shao, and the limiting argument remain on paper, and the 15 serialized witnesses reside at the finite verification tier).

---

## 1. Introduction

A **balanced binary frequency square** of even order $n$, denoted an $F(n; n/2, n/2)$ square, is an $n \times n$ matrix over $\{0, 1\}$ in which every row and every column contains exactly $n/2$ zeros and $n/2$ ones. Two such squares $A$ and $B$ are **orthogonal** if each of the four ordered pairs $(0, 0), (0, 1), (1, 0), (1, 1)$ occurs exactly $n^2 / 4$ times among the $n^2$ entry pairs $(A_{i, j}, B_{i, j})$. A set of $k$ pairwise orthogonal balanced binary frequency squares is called a family of **mutually orthogonal frequency squares** (MOFS), and we write $F(n) = F(n; n/2, n/2)$ for the maximum cardinality $k$ of such a family.

Mapping $0 \mapsto -1$ and $1 \mapsto +1$ identifies balanced binary frequency squares with matrices $S \in \{-1, +1\}^{n \times n}$ whose row sums and column sums all vanish; orthogonality of two balanced sign squares $S, T$ is equivalent to the Frobenius inner product condition $\langle S, T \rangle = \sum_{i, j} S_{i, j} T_{i, j} = 0$. Since the real subspace of $n \times n$ matrices with zero row and column sums has dimension $(n - 1)^2$, every family satisfies $F(n) \le (n - 1)^2$.

When $n \equiv 0 \pmod 4$, Federer (1977) showed that any Hadamard matrix of order $n$ yields a complete set of $(n - 1)^2$ mutually orthogonal $F(n; n/2, n/2)$ squares (see also de Launey, 1987; Laywine and Mullen, 1998, 2001; Li, Zhang, and Du, 2014). By contrast, when $n \equiv 2 \pmod 4$ with $n > 2$, Britz, Cavenagh, Mammoliti, and Wanless (2020) proved that complete sets of size $(n - 1)^2$ do not exist, giving the established peer-reviewed general upper bound
$$F(n) \le (n - 1)^2 - 1 \qquad (n \equiv 2 \pmod 4,\; n > 2),$$
while establishing the uniform lower bound $F(n) \ge 17$ for all $n \equiv 2 \pmod 4$, $n \ge 6$ (Britz et al., 2020, Theorem 25). (In a non-peer-reviewed October 2026 preprint/public disclosure, Nyam-Osor, DOI `10.5281/zenodo.23615150`, reported a stronger upper bound $(n - 2)^2 + 1$; this does not compete with the lower bounds established here.) Subsequent peer-reviewed structural work on binary and mixed-type MOFS and their maximal sets includes Jedwab and Popatia (2020), Cavenagh, Mammoliti, and Wanless (2021), Rahim and Cavenagh (2023), Bodkin and Wanless (2024), and Bodkin, Cavenagh, and Wanless (2026).

### 1.1 Algebraic Lineage and Novel Contributions

The underlying $4\text{-}\{q^2; q(q-1)/2; q(q-2)\}$ supplementary difference set (4-SDS), quartic-character, and radial-Legendre energy classes over $\mathbb{F}_q^2$ belong to the classical Hadamard and SDS literature, originating with **Xia and Liu (1991, *JCTA* 58, 310-317; 1996, *JSPI* 51, 283-291)** and developed further by **Xia, Xia, Seberry, and Zuo (2005, *AJC* 32, 61-78)**, **Leung, Ma, and Schmidt (2006, *JCTA* 113, 822-838; preprint 2005)**, **Xia, Xia, and Seberry (2007, *AJC* 37, 117-126)**, and **T. Xia, Zuo, M. Xia, and Seberry (2023, *AJC* 85, 220-227)**.

What distinguishes balanced binary MOFS$(2q; q, q)$ from a raw 4-SDS or regular Hadamard matrix of order $4q^2$ is the simultaneous requirement of exact row/column balance across four distinct affine projection directions. Our own predecessor public release [`waydelyle/binary-mofs-order-2mod4-169`](https://github.com/waydelyle/binary-mofs-order-2mod4-169) (`v1.0.0`, DOI `10.5281/zenodo.25771098`, published 2026-12-29 22:13 UTC) introduced the four-block translation and 4-direction margin-matching method (profiles, directional energy, cross-term cancellation, and four matching edges) for finite instances $q \in \{5, 7, 9, 11, 13\}$. Building on that predecessor release, the novel algebraic and formal contributions of the present release are:
- **(a) General pure-integer Radon-sum proof and formalization (Theorem 2.2):** A self-contained, pure-integer proof and Lean 4 formalization of the SDS-to-MOFS $2 \times 2$ block translation and 4-direction margin-matching criterion over arbitrary odd finite fields $\mathbb{F}_q$ (requiring no additive characters or Gauss sums).
- **(b) The base-field quartic reflection proof (Theorem 3.1):** An explicit reflection construction over $\mathbb{F}_q$ alone (using an anisotropic norm $N(x, y) = x^2 + cxy + dy^2$, direct fourth root $i_0 = d^{(q-1)/4}$, and exact 8-cell sign balancing) that avoids any search over block certificates (requiring only deterministic base-field parameter scans for $d, c, t$ and a parity branch on cell counts) and satisfies all five hypotheses of Theorem 2.2 simultaneously for every odd prime power $q \equiv 1 \pmod 4$.
- **(c) Elementary zero-PNT, asymptotic, and constant-floor lifting (Theorems 4.3, 5.1, 6.1) with Lean 4.36.0 formalization:** Turning the infinite quadratic family into unconditional near-quadratic, universal linear, uniform $1/16$ asymptotic, and explicit constant lower bounds across all $n \equiv 2 \pmod 4$.

### 1.2 Prior Disclosure and Literature Positioning

We separate **peer-reviewed literature** from **public non-peer-reviewed disclosures and preprints** in the landscape below.

Among public non-peer-reviewed disclosures prior to this release:
- **Nyam-Osor (October 2026, DOI `10.5281/zenodo.23615150`, preprint/public disclosure):** Reported a stronger upper bound $F(n) \le (n - 2)^2 + 1$.
- **`12fn/open-math-progress` (commit `4247efc7`, published 2026-12-20, public non-peer-reviewed disclosure):** Provided an earlier Lean 4 + Mathlib formalization proving existence of $39$ balanced binary MOFS at order $10$ (exceeding our baseline $q = 5$ size $25$) and exact $39$-square counts at every order $10 + 4b$.
- **Lyle (2026, `waydelyle/binary-mofs-order-2mod4-169`, `v1.0.0`, DOI `10.5281/zenodo.25771098`, published 2026-12-29 22:13 UTC, public non-peer-reviewed disclosure):** Introduced the four-block $\mathbb{F}_q^2$ translation and margin-matching method for finite instances and disclosed direct witnesses for $q \in \{5, 7, 9, 11, 13\}$ ($k = 25, 49, 81, 121, 169$) together with the constant floor $F(n) \ge 169$ ($n \ge 38$).

The present release extends our predecessor disclosure by:
1. proving the general integer translation theorem (Theorem 2.2) and the infinite quadratic family $F(2q; q, q) \ge q^2$ for all prime powers $q \equiv 1 \pmod 4$ (Theorem 3.1);
2. establishing the unconditional elementary zero-PNT bound $F(n) = \Omega(n^2 / \log n)$ and universal linear bound $F(n) \ge n/2$ for all $n \equiv 2 \pmod 4$, $n \ge 2$ (Theorem 4.3);
3. proving the uniform quadratic asymptotic bound $\liminf_{n \equiv 2 \pmod 4} F(n)/n^2 \ge 1/16$ (Theorem 5.1);
4. adding **9 genuinely new direct world-record witnesses** for $q \in \{17, 19, 23, 25, 27, 29, 31, 37, 41\}$ up to $F(82; 41, 41) \ge 1{,}681$ and raising the uniform constant floors to $F(n) \ge 841$ ($n \ge 82$) and $F(n) \ge 961$ ($n \ge 90$); and
5. formalizing the infinite quadratic family and uniform lower bounds in Lean 4.36.0 + Mathlib (distinct from the earlier December 20, 2026 public Lean 4 + Mathlib repository `12fn/open-math-progress`, commit `4247efc7`, which proves the 39-square family at order $10$ and orders $10 + 4b$, and alongside `google-deepmind/formal-papers` `PaperLib/Combinatorics/HadamardMatrix/` for prior Lean Paley, Hadamard, and SDS formalizations).

| Source | Status | Scope of Orders $n \equiv 2 \pmod 4$ | Bound on $F(n)$ | Method / Dependency |
|---|---|---|---|---|
| Federer (1977); de Launey (1987); Laywine and Mullen (1998, 2001) | Peer-reviewed | $n \equiv 0 \pmod 4$ (and tables/monograph) | $F(n) = (n-1)^2$ for Hadamard $n$ | Hadamard / difference matrices |
| Britz, Cavenagh, Mammoliti, and Wanless (2020) | Peer-reviewed | $n = 6$; border extension (Lemma 22, Thm 23, Cor 24); uniform floor (Thm 25) | $F(6) = 17$; $F(n) \ge 17$ ($n \ge 6$, Thm 25); $F(n) \le (n-1)^2 - 1$ | Exhaustive construction + Hadamard tiling |
| Jedwab and Popatia (2020); Cavenagh, Mammoliti, and Wanless (2021) | Peer-reviewed | General $n$ | Linear representations & maximal sets | Odd-relation maximality (JP20 *JCMCC* 116 Thm 13; BCMW20 Thm 4) |
| Rahim and Cavenagh (2023) (+ Britz et al. 2020 borders) | Peer-reviewed | $n = 2p$ (odd prime $p$); border-implied orders | $F(2p) \ge p - 1$; implied $F(50), F(54) \ge 22$ ($p=23$, $b=2,4$) | Algebraic prime-order construction + Hadamard borders |
| Bodkin and Wanless (2024); Bodkin, Cavenagh, and Wanless (2026) | Peer-reviewed | $n \equiv 2 \pmod 4$ | Mixed-type bounds; $F(6)=17$ (BW24 Thm 6.2); Doehlert-Klee designs | Parity and structural obstructions |
| Nyam-Osor (Oct 2026, DOI `10.5281/zenodo.23615150`) | Preprint / public disclosure | $n \equiv 2 \pmod 4$ | Upper bound $F(n) \le (n - 2)^2 + 1$ | Reported upper-bound preprint (not peer-reviewed) |
| `12fn/open-math-progress` (commit `4247efc7`, 2026-12-20) | Public disclosure (Lean 4) | $n = 10$ and $n = 10 + 4b$ | $F(10 + 4b) \ge 39$ | Lean 4 + Mathlib certificate + border extension (not peer-reviewed) |
| Lyle (2026, `v1.0.0`, DOI `10.5281/zenodo.25771098`) | Public disclosure | Direct $q \in \{5, 7, 9, 11, 13\}$; $n \ge 38$ | $F(2q) \ge q^2$ ($q = 5..13$, max $169$); $F(n) \ge 169$ ($n \ge 38$) | Introduced four-block translation & margin matching for finite instances |
| **This work -- Theorem 3.1** | **Public release (Lean 4)** | **Every prime power $q \equiv 1 \pmod 4$, $n = 2q$** | **$F(2q) \ge q^2 = n^2 / 4$** | **Base-field Quartic Reflection (no block-certificate search, zero extension field)** |
| **This work -- Theorem 4.3** | **Public release (Lean 4)** | **Every $n = 2r \equiv 2 \pmod 4$, $n \ge 2$** | **$F(2r) \ge \max(r, \lfloor r^2 / (25 + 10 \lfloor \log_2 r \rfloor) \rfloor)$** | **Binary digit-clearing border tiling (zero PNT, zero analytic NT)** |
| **This work -- Theorem 5.1** | **Public release (hybrid)** | **All sufficiently large $n \equiv 2 \pmod 4$** | **$\liminf F(n)/n^2 \ge 1/16$** | **Lean 4 3-prime reduction + on-paper PNT & Matomaki-Maynard-Shao (2017)** |
| **This work -- Suite & Floors** | **Public release** | **9 new records $q = 17..41$; all $n \ge 82$ / $n \ge 90$** | **$F(82) \ge 1{,}681$; $F(n) \ge 841$ ($n \ge 82$); $F(n) \ge 961$ ($n \ge 90$)** | **Deterministic generator + exact C++20 verifier + Lean 4.36.0** |

### 1.3 Paper Organization

Section 2 presents the pure-integer Radon-sum translation reduction over arbitrary odd finite fields $\mathbb{F}_q$. Section 3 proves the Quartic Reflection Theorem using only base-field arithmetic over $\mathbb{F}_q$ ($i_0 = d^{(q-1)/4}$, $f(x) = x + d/x$), followed by a brief supplementary remark on an independent $\mathrm{SL}(2, q)$ second-moment sketch. Section 4 proves the elementary zero-PNT near-quadratic and universal $n/2$ bounds via binary digit clearing. Section 5 proves the uniform asymptotic bound $\liminf F(n)/n^2 \ge 1/16$ and records an optional Zulauf 4-prime alternative. Section 6 documents the 15-order verified witness suite (highlighting the 9 new direct world records $q = 17..41$), the uniform $k \ge 841$ and $k \ge 961$ floors, and the $q \equiv 3 \pmod 4$ structural obstructions reconciled with Xia and Liu (1996) and Leung, Ma, and Schmidt (2006; preprint 2005). Section 7 gives a direct specialization, integer-Bessel alternative proof, and Lean 4 formalization of Britz et al. (2020, Theorem 4) and Jedwab and Popatia (2020, *JCMCC* 116, Theorem 13) for strict inclusion maximality of all $q^2$-translation families. Section 8 details the scoped Lean 4.36.0 + Mathlib formalization and verification ledger. Section 9 records supplementary/exploratory structural obstructions for future work.

---

## 2. Pure-Integer Radon-Sum Translation Reduction

Let $\mathbb{F} = \mathbb{F}_q$ be a finite field of odd prime-power order $q = p^r$, let $\chi : \mathbb{F} \to \{-1, 0, +1\}$ be its quadratic character ($\chi(0) = 0$, $\chi(t) = +1$ for nonzero squares, $\chi(t) = -1$ for non-squares), and let $V = \mathbb{F}^2$. Represent the $q + 1$ projective directions $D = \mathrm{PG}(1, q)$ by the explicit vectors
$$v_t = (1, t) \quad (t \in \mathbb{F}), \qquad v_\infty = (0, 1).$$
For $d \in D$, define the determinant linear functional $D_d : V \to \mathbb{F}$ by $D_d(z) = \det(z, v_d)$, where $\det((x_1, y_1), (x_2, y_2)) = x_1 y_2 - y_1 x_2$. Define the $(q + 1) \times (q + 1)$ Paley determinant conference matrix $C$ by
$$C_{d, e} = \chi(\det(v_e, v_d)) \qquad (d, e \in D).$$

**Lemma 2.1 (Conference Identities).** For every odd prime power $q$, $C$ has zero diagonal, off-diagonal entries in $\{-1, +1\}$, and satisfies $C^T = \chi(-1) C$ and $C^T C = C C^T = q I_{q + 1}$.

*Proof.* Diagonal entries vanish since $\det(v_d, v_d) = 0$, and off-diagonal determinants are nonzero. Antisymmetry of $\det$ gives $C_{e, d} = \chi(-\det(v_e, v_d)) = \chi(-1) C_{d, e}$. For $d = e$, $\sum_{f \in D} C_{d, f}^2 = q$. For distinct $d, e \in D$, as $f$ ranges over $D \setminus \{d, e\}$ the ratio $\det(v_f, v_e)/\det(v_f, v_d)$ visits every element of $\mathbb{F}^\times$ exactly once (since $v_d, v_e$ form a basis of $V$), so $\sum_{f \in D} C_{d, f} C_{e, f} = \sum_{u \in \mathbb{F}^\times} \chi(u) = 0$. $\square$

Now fix four integer vector pairs $(a_h, x_h) \in \{-1, 0, +1\}^D \times \{-1, 0, +1\}^D$ for $h \in \{0, 1, 2, 3\}$, and set $b_h = C x_h \in \mathbb{Z}^D$. Define four radial-Legendre sign functions $g_h : V \to \{-1, +1\}$ by
$$g_h(0) = 1, \qquad g_h(t v_d) = a_h(d) + \chi(t) x_h(d) \quad (t \in \mathbb{F}^\times,\; d \in D).$$
The support-partition condition $a_h(d)^2 + x_h(d)^2 = 1$ guarantees that exactly one of $a_h(d), x_h(d)$ is nonzero (in $\{-1, +1\}$), so $g_h(v) \in \{-1, +1\}$ everywhere. Note that Hypotheses (1)-(4) below correspond to the $4\text{-}\{q^2; q(q-1)/2; q(q-2)\}$ SDS autocorrelation condition in the radial-Legendre setting of Xia and Liu (1991, 1996) and T. Xia et al. (2023), while **Hypothesis (5)** is the 4-direction margin-matching condition needed to assemble the four blocks into balanced binary MOFS$(2q; q, q)$.

**Theorem 2.2 (SDS-to-MOFS $2 \times 2$ Block Translation Criterion).** *Suppose $(a_h, x_h)$ ($h \in \{0, 1, 2, 3\}$) and four distinct directions $r_0, r_1, c_0, c_1 \in D$ satisfy:*
1. *(Support partition)* $a_h(d)^2 + x_h(d)^2 = 1$ *for all $h \in \{0, 1, 2, 3\}$ and $d \in D$.*
2. *(Unit constant sum)* $\sum_{d \in D} a_h(d) = 1$ *for all $h \in \{0, 1, 2, 3\}$.*
3. *(Directional energy balance)* $\sum_{h = 0}^3 b_h(d)^2 = q \sum_{h = 0}^3 x_h(d)^2$ *for all $d \in D$.*
4. *(Cross-term cancellation when $q \equiv 1 \pmod 4$)* *If $\chi(-1) = +1$, then $\sum_{h = 0}^3 a_h(d) b_h(d) = 0$ for all $d \in D$.*
5. *(Four margin matches)* *Relabeling the four blocks by $i, j \in \{0, 1\}$ via $(00, 01, 10, 11) \leftrightarrow (0, 1, 2, 3)$, the pairs $(00, 01)$, $(10, 11)$, $(00, 10)$, and $(01, 11)$ agree in both $a$ and $b$ at $r_0, r_1, c_0, c_1$ respectively.*

*Then $F(2q; q, q) \ge q^2$. Explicitly, indexing the $2q \times 2q$ grid by $(i, \alpha) \in \{0, 1\} \times \mathbb{F}$ (rows) and $(j, \beta) \in \{0, 1\} \times \mathbb{F}$ (columns), the $q^2$ sign squares $S^{(u)}$ ($u \in V$) defined on block $(i, j)$ by*
$$S^{(u)}_{(i, D_{r_i}(v)),\, (j, D_{c_j}(v))} = (-1)^{i + j} g_{ij}(v + u) \qquad (v \in V)$$
*map under $s \mapsto (1 + s)/2$ to $q^2$ mutually orthogonal balanced binary frequency squares of order $2q$.*

*Proof (finite integer sums only; no additive characters or Gauss sums).*
First, summing $g_h$ over $V$ gives $\sum_{v \in V} g_h(v) = 1 + \sum_{d \in D} (q - 1) a_h(d) = q$ because $\sum_{t \in \mathbb{F}^\times} \chi(t) = 0$ and $\sum_d a_h(d) = 1$.

Next, compute the Radon line sum $L_h(d, t) := \sum_{D_d(z) = t} g_h(z)$ for each $d \in D$ and $t \in \mathbb{F}$. Set $P(t) := q [t = 0] - 1$, where $[\cdot]$ is the Iverson bracket.
- At $t = 0$, the fiber $\{s v_d : s \in \mathbb{F}\}$ contributes $1 + (q - 1) a_h(d) = 1 + a_h(d) P(0) + b_h(d) \chi(0)$.
- At $t \ne 0$, every $z$ in the fiber is nonzero and writes uniquely as $z = s v_e$ with $e \in D \setminus \{d\}$ and $s = t / \det(v_e, v_d) \in \mathbb{F}^\times$. Since $\chi$ takes values in $\{-1, +1\}$ on $\mathbb{F}^\times$, $\chi(s) = \chi(t) \chi(\det(v_e, v_d)) = \chi(t) C_{d, e}$. Summing over $e \ne d$ yields
  $$L_h(d, t) = \sum_{e \ne d} a_h(e) + \chi(t) \sum_{e \ne d} C_{d, e} x_h(e) = (1 - a_h(d)) + b_h(d) \chi(t) = 1 + a_h(d) P(t) + b_h(d) \chi(t).$$

Thus $L_h(d, t) = 1 + a_h(d) P(t) + b_h(d) \chi(t)$ holds identically for all $t \in \mathbb{F}$. Now evaluate three elementary correlation sums over $t \in \mathbb{F}$ for any $s \in \mathbb{F}$:
1. $\sum_{t \in \mathbb{F}} P(t) P(t + s) = q^2 [s = 0] - 2q + q = q P(s)$.
2. $\sum_{t \in \mathbb{F}} \chi(t) \chi(t + s) = P(s)$. Indeed, at $s = 0$ the sum is $q - 1 = P(0)$. At $s \ne 0$, the term $t = -s$ vanishes, and on $\mathbb{F} \setminus \{-s\}$ the bijection $u = t / (t + s)$ (inverse $t = s u / (1 - u)$) maps $\mathbb{F} \setminus \{-s\}$ onto $\mathbb{F} \setminus \{1\}$ with $\chi(t) \chi(t + s) = \chi(u)$ (valid at $t = 0$ as well since both sides equal $0$); hence the sum is $(\sum_{u \in \mathbb{F}} \chi(u)) - \chi(1) = -1 = P(s)$.
3. $\sum_{t \in \mathbb{F}} (P(t) \chi(t + s) + \chi(t) P(t + s)) = q(\chi(s) + \chi(-s))$, which vanishes automatically if $\chi(-1) = -1$ and is canceled upon summing over $h$ by Hypothesis (4) if $\chi(-1) = +1$.

Using $\sum_t P(t) = \sum_t \chi(t) = 0$ together with Hypotheses (1), (3), and (4), we obtain for every $d \in D$ and $s \in \mathbb{F}$:
$$\sum_{h = 0}^3 \sum_{t \in \mathbb{F}} L_h(d, t) L_h(d, t + s) = 4q + \left(q \sum_{h = 0}^3 a_h(d)^2 + \sum_{h = 0}^3 b_h(d)^2\right) P(s) = 4q + 4q P(s) = 4q^2 [s = 0].$$

Now fix any shift $u \in V$ and sum this identity over all $d \in D$ at $s = D_d(u)$. On the right-hand side, $D_d(u) = 0$ holds for all $q + 1$ directions if $u = 0$ and for exactly $1$ direction if $u \ne 0$, giving $4q^2 (1 + q [u = 0])$. On the left-hand side, $\sum_{t \in \mathbb{F}} L_h(d, t) L_h(d, t + D_d(u))$ counts $\sum_{v, w \in V : D_d(w - v - u) = 0} g_h(v) g_h(w)$. Summing over $d \in D$, each ordered pair $(v, w)$ with $w - v = u$ is counted $q + 1$ times while each pair with $w - v \ne u$ is counted once. Therefore:
$$\sum_{h = 0}^3 \left(\sum_{v \in V} g_h(v)\right)^2 + q \sum_{h = 0}^3 \sum_{v \in V} g_h(v) g_h(v + u) = 4q^2 (1 + q [u = 0]).$$
Since $\sum_{v \in V} g_h(v) = q$, the first term is $4q^2$. Subtracting $4q^2$ and dividing by the positive integer $q$ in $\mathbb{Z}$ proves the exact autocorrelation vanishing identity:
$$\sum_{h = 0}^3 \sum_{v \in V} g_h(v) g_h(v + u) = 4q^2 [u = 0].$$

Finally, since $r_0, r_1, c_0, c_1$ are distinct, $(D_{r_i}, D_{c_j}) : V \to \mathbb{F}^2$ is a bijection for every $(i, j) \in \{0, 1\}^2$. In square $S^{(u)}$, row $(i, t)$ sums to $(-1)^i \bigl(L_{i0}(r_i, t + D_{r_i}(u)) - L_{i1}(r_i, t + D_{r_i}(u))\bigr) = 0$ by Hypothesis (5) on $r_i$, and similarly every column sum vanishes by Hypothesis (5) on $c_j$. For distinct $u_1, u_2 \in V$, the Frobenius inner product is $\langle S^{(u_1)}, S^{(u_2)} \rangle = \sum_{h = 0}^3 \sum_{v \in V} g_h(v) g_h(v + (u_2 - u_1)) = 0$. Since both squares are balanced, $\sum (1 + \varepsilon_1 S^{(u_1)})(1 + \varepsilon_2 S^{(u_2)}) = 4q^2$ for all $\varepsilon_1, \varepsilon_2 \in \{-1, +1\}$, so all four binary joint counts equal $q^2$. $\square$

---

## 3. The Quartic Reflection Theorem ($F(2q; q, q) \ge q^2$ for All Prime Powers $q \equiv 1 \pmod 4$)

We now prove our main algebraic existence theorem using a self-contained base-field construction operating strictly inside $\mathbb{F}_q$ with no quadratic field extension $\mathbb{F}_{q^2}$ and no primitive roots. Credit for the underlying $q \equiv 1 \pmod 4$ quartic-character $4\text{-}\{q^2; q(q-1)/2; q(q-2)\}$ supplementary difference set (4-SDS) engine and its radial-Legendre energy decomposition belongs to **Xia and Liu (1991, *JCTA* 58(2), 310-317)**. Building directly on the Xia-Liu (1991) SDS engine, our contribution here is twofold: (i) formulating the quartic character strictly over the base field $\mathbb{F}_q$ via an anisotropic norm and direct fourth root $i_0 = d^{(q-1)/4}$, and (ii) pairing the character with a projective reflection $T(x, y) = (x, -y)$ and exact 8-cell sign balancing specifically engineered to satisfy the 4-direction margin-matching condition (Hypothesis 5 of Theorem 2.2) simultaneously.

**Theorem 3.1 (Quartic Reflection Theorem).** *For every odd prime power $q = p^r \equiv 1 \pmod 4$, there exist explicit vectors $(a_h, x_h)$ and four distinct directions $r_0, r_1, c_0, c_1 \in \mathrm{PG}(1, q)$ satisfying all five hypotheses of Theorem 2.2. Consequently, $F(2q; q, q) \ge q^2$.*

### 3.1 Base-Field Anisotropic Norm and Direct Fourth Root

Since $q \equiv 1 \pmod 4$ is odd, $\chi(-1) = +1$ and there exists a non-square $d \in \mathbb{F}_q^\times$ ($\chi(d) = -1$).

**Lemma 3.2 (Discriminant Existence via $f(x) = x + d/x$ Pigeonhole).** *For any non-square $d \in \mathbb{F}_q^\times$ ($q$ odd), there exists a nonzero $c \in \mathbb{F}_q^\times$ such that $c^2 - 4d$ is a non-square in $\mathbb{F}_q$.*

*Proof.* Define $f : \mathbb{F}_q \to \mathbb{F}_q$ by $f(0) = 0$ and $f(x) = x + d/x$ for $x \ne 0$. Since $d \ne 1$ (as $1$ is a square and $d$ is not), $f(1) = 1 + d = f(d)$ is a collision on the finite set $\mathbb{F}_q$, so $f$ is not surjective. Pick any $c \in \mathbb{F}_q \setminus \mathrm{im}(f)$. Since $0 = f(0)$, we have $c \ne 0$. If $c^2 - 4d = y^2$ for some $y \in \mathbb{F}_q$, then $x = (c + y)/2$ satisfies $x(c - x) = d \ne 0$, whence $x \ne 0$ and $f(x) = x + d/x = c$, contradicting $c \notin \mathrm{im}(f)$. Thus $c^2 - 4d$ is a non-square. $\square$

Fix such $(d, c)$ and define the **base-field norm** $N : \mathbb{F}_q^2 \to \mathbb{F}_q$ and multiplication matrices $M_z$ ($z = (u, v) \in \mathbb{F}_q^2$) by
$$N(x, y) = x^2 + cxy + dy^2, \qquad M_{(u, v)} = \begin{pmatrix} u & -dv \\ v & u + cv \end{pmatrix}.$$

**Lemma 3.3 (Norm Anisotropy and Multiplicativity).**
1. $N(x, y) = 0$ *if and only if $(x, y) = (0, 0)$.*
2. *For all $z, w \in \mathbb{F}_q^2$, $M_z (1, 0)^T = z$, $\det(M_z) = N(z)$, and $N(M_z w) = N(z) N(w)$.*

*Proof.* Completing the square in odd characteristic gives $4 N(x, y) = (2x + cy)^2 - (c^2 - 4d) y^2$; since $c^2 - 4d$ is a non-square, this vanishes iff $y = 0$ and $2x = 0$. The three identities for $M_z$ are direct polynomial identities over $\mathbb{Z}[u, v, x, y, c, d]$. $\square$

Define the direct fourth root of unity in $\mathbb{F}_q^\times$ by
$$i_0 := d^{(q - 1)/4} \in \mathbb{F}_q^\times.$$
Because $d$ is a non-square, Euler's criterion immediately gives $i_0^2 = d^{(q - 1)/2} = \chi(d) = -1$. The four elements $\{1, -1, i_0, -i_0\} \subset \mathbb{F}_q^\times$ are the distinct fourth roots of unity in $\mathbb{F}_q$.

For every nonzero $z \in V \setminus \{0\}$, $N(z) \ne 0$, so
$$W(z) := N(z)^{(q - 1)/4} \in \{1, -1, i_0, -i_0\}.$$
Decode $W(z)$ into an integer Gaussian unit $\widetilde{W}(z) = u \cdot \mathbf{i}^j \in \{\pm 1, \pm \mathbf{i}\}$ (where $1 \mapsto +1$, $-1 \mapsto -1$, $i_0 \mapsto +\mathbf{i}$, $-i_0 \mapsto -\mathbf{i}$), with **color** $j(z) \in \{0, 1\}$ and **sign** $u(z) \in \{-1, +1\}$. Four properties follow immediately:
1. **Homogeneity:** $N(t z) = t^2 N(z)$, so $W(t z) = t^{(q-1)/2} W(z) = \chi(t) W(z)$. Hence $j(z)$ depends only on $[z] \in D$, and $u(t z) = \chi(t) u(z)$.
2. **Explicit fixed-point colors:** $W(1, 0) = 1$ (color $0$, sign $+1$) and $W(0, 1) = d^{(q-1)/4} = +i_0$ (color $1$, sign $+1$).
3. **Balanced odd color counts:** Multiplication by $M_{(0, 1)}$ satisfies $N(M_{(0, 1)} z) = d N(z)$, so $W(M_{(0, 1)} z) = i_0 W(z)$. Thus $M_{(0, 1)}$ induces a bijection on $D$ swapping color $0$ and color $1$, proving that both colors have cardinality $(q + 1)/2$, which is **odd** since $q \equiv 1 \pmod 4$.
4. **Multiplicativity in $\mathbb{Z}[\mathbf{i}]$:** By the 4-by-4 table of $\{1, -1, i_0, -i_0\}$, $\widetilde{W}(M_z w) = \widetilde{W}(z) \widetilde{W}(w)$, and $\chi(N(z)) \widetilde{W}(z) = \overline{\widetilde{W}(z)}$ because $W(z)^2 = N(z)^{(q-1)/2} = \chi(N(z))$.

### 3.2 Character Transform and Existence of a Color-Swapped Reflection Pair

Define the $\mathbb{Z}[\mathbf{i}]$-valued vector $Z : D \to \{\pm 1, \pm \mathbf{i}\}$ by $Z(d) = \widetilde{W}(v_d)$, and define the reflection involution $T(x, y) = (x, -y)$ on $V$. Since $\det(T) = -1$ and $\chi(-1) = +1$, $T$ preserves the determinant character. Its only fixed projective directions are $v_0 = (1, 0)$ (color $0$) and $v_\infty = (0, 1)$ (color $1$, since $T(0, 1) = -(0, 1)$ and $\chi(-1) = +1$).

**Lemma 3.4 (Gaussian Eigen-Conjugation; cf. Xia and Liu, 1991).** *Let $(C Z)(v_0) = A + \mathbf{i} B \in \mathbb{Z}[\mathbf{i}]$. Then $A^2 + B^2 = q$ (with $A$ even and $B$ odd, so $B \ne 0$ always), and for every $z \in D$:*
$$(C Z)(z) = \overline{\widetilde{W}(z)} (A + \mathbf{i} B), \qquad (C (Z \circ T))(z) = \overline{\widetilde{W}(T z)} (A + \mathbf{i} B).$$

*Proof.* In $(C Z)(z) = \sum_{w \in D} \chi(\det(w, z)) \widetilde{W}(w)$, substitute $w \mapsto M_z w$. Because $M_z$ is invertible, this reindexes $D$ (rescaling by $t \in \mathbb{F}_q^\times$ multiplies both factors by $\chi(t)$ and cancels via $\chi(t)^2 = 1$). Using $\det(M_z w, M_z (1, 0)) = N(z) \det(w, (1, 0))$ and $\widetilde{W}(M_z w) = \widetilde{W}(z) \widetilde{W}(w)$, we obtain
$$(C Z)(z) = \chi(N(z)) \widetilde{W}(z) (C Z)(1, 0) = \overline{\widetilde{W}(z)} (A + \mathbf{i} B).$$
The reflected formula follows identically from $\chi(\det(T w, T z)) = \chi(-\det(w, z)) = \chi(\det(w, z))$. Summing $|(C Z)(z)|^2$ over $D$ and applying Lemma 2.1 ($C^T C = q I$) yields $(q + 1)(A^2 + B^2) = q(q + 1)$, so $A^2 + B^2 = q$. Note that $A$ vanishes whenever $q = p^{2s}$ with $p \equiv 3 \pmod 4$ (e.g., $q = 9, 49, 81, 121$); nothing in the construction below ever divides by $A$ or assumes $A \ne 0$. $\square$

**Lemma 3.5 (Existence of a Color-Swapped Pair $(t, -t)$).** *There exists $t \in \mathbb{F}_q^\times$ such that $v_t = (1, t)$ has color $0$ and $T v_t = (1, -t)$ has color $1$.*

*Proof.* Suppose for contradiction that $T$ preserves color on all of $D$. Since $N(1, \pm t) \ne 0$ for all $t \in \mathbb{F}_q$ by Lemma 3.3, Euler's criterion says color equality at $t$ is equivalent to $N(1, t)^{(q - 1)/2} = N(1, -t)^{(q - 1)/2}$. Hence the polynomial
$$P(X) = (1 + cX + dX^2)^{(q - 1)/2} - (1 - cX + dX^2)^{(q - 1)/2} \in \mathbb{F}_q[X]$$
vanishes at all $q$ elements of $\mathbb{F}_q$. However, $\deg P \le q - 1 < q$, while the coefficient of $X$ in $P(X)$ is $2 \cdot \frac{q - 1}{2} c = (q - 1) c = -c \ne 0$ in $\mathbb{F}_q$ (since $q = 0$ in $\mathbb{F}_q$ and $c \ne 0$). Thus $P(X)$ is nonzero of degree $< q$, contradicting that it has $q$ roots. Therefore some $t_0 \in \mathbb{F}_q^\times$ has opposite colors at $(1, t_0)$ and $(1, -t_0)$; choosing $t \in \{t_0, -t_0\}$ with color $0$ at $(1, t)$ completes the proof. $\square$

### 3.3 Four-Block Assembly and Exact 8-Cell Sign Balancing

Fix a deterministic $t \in \mathbb{F}_q^\times$ from Lemma 3.5. Write $\widetilde{W}(v_z) = u_z \mathbf{i}^{j_z}$ and $\widetilde{W}(T v_z) = v_z \mathbf{i}^{k_z}$ for each $z \in D$, with $j_z, k_z \in \{0, 1\}$ and $u_z, v_z \in \{-1, +1\}$. Define $\alpha_0 := 1$ and $\alpha_1 := -u_t v_t \in \{-1, +1\}$.

Construct four blocks $U_0, U_1$ (original) and $V_0, V_1$ (reflected) by assigning, at each direction $z \in D$,
$$s_z := \alpha_{j_z} u_z, \qquad s'_z := \alpha_{k_z} v_z, \qquad h_z := -s_z s'_z \in \{-1, +1\},$$
and setting
$$x_{U_{j_z}}(z) = s_z, \quad x_{U_{1 - j_z}}(z) = 0, \qquad x_{V_{k_z}}(z) = s'_z, \quad x_{V_{1 - k_z}}(z) = 0.$$
By Lemma 3.4, the transforms satisfy at every $z \in D$:
$$b_{U_{j_z}}(z) = (-1)^{j_z} A s_z, \qquad b_{U_{1 - j_z}}(z) = \alpha_0 \alpha_1 B s_z,$$
$$b_{V_{k_z}}(z) = (-1)^{k_z} A s'_z, \qquad b_{V_{1 - k_z}}(z) = \alpha_0 \alpha_1 B s'_z.$$

1. **Exact energy balance:** For every $z \in D$, $\sum_{h} b_h(z)^2 = (A^2 + B^2)(s_z^2 + (s'_z)^2) = 2q = q \sum_h x_h(z)^2$.
2. **Pointwise cross-term cancellation:** At each $z \in D$, set $a_{U_{j_z}}(z) = a_{V_{k_z}}(z) = 0$ and assign
   $$a_{U_{1 - j_z}}(z) = e_z, \qquad a_{V_{1 - k_z}}(z) = h_z e_z$$
   for a single free sign $e_z \in \{-1, +1\}$. Then $\sum_h a_h(z) b_h(z) = \alpha_0 \alpha_1 B e_z (s_z + h_z s'_z) = 0$ identically because $s_z + h_z s'_z = s_z (1 - (s'_z)^2) = 0$.
3. **Four margin matches (Hypothesis 5):** Place the blocks in the $2 \times 2$ layout $\begin{pmatrix} U_0 & V_0 \\ V_1 & U_1 \end{pmatrix}$ and choose the four distinct directions $(r_0, r_1, c_0, c_1) = (0, \infty, t, -t)$. At all four directions, both matched blocks are active ($a = 0$ on both):
   - At $0$: $j = k = 0$, $u = v = +1$, $s = s' = +1$, so $b_{U_0}(0) = A = b_{V_0}(0)$.
   - At $\infty$: $j = k = 1$, $u = v = +1$, $s = s' = \alpha_1$, so $b_{V_1}(\infty) = -A \alpha_1 = b_{U_1}(\infty)$.
   - At $t$: $j = 0, k = 1$, so $s_t = u_t$ and $s'_t = \alpha_1 v_t = -u_t = -s_t$, giving $b_{U_0}(t) = A s_t = -A s'_t = b_{V_1}(t)$ and $h_t = +1$.
   - At $-t$: $j = 1, k = 0$, and $T$ exchanges $(s, s')$, giving $b_{V_0}(-t) = A s'_{-t} = -A s_{-t} = b_{U_1}(-t)$ and $h_{-t} = +1$.
   (When $A = 0$, every matched $b$-value is identically $0 = 0$.)
4. **Solving $\sum_{z \in D} a_h(z) = 1$ across the 8 cells $(j, k, h)$:** Partition $D$ into the 8 subsets $G(j, k, h) = \{z \in D : (j_z, k_z, h_z) = (j, k, h)\}$ of size $N(j, k, h)$. Because $T$ swaps $(j, k)$ and preserves $h$ (fixing only $0 \in G(0, 0, -1)$ and $\infty \in G(1, 1, -1)$), we have exact parity invariants:
   - $N(0, 0, +1)$ and $N(1, 1, +1)$ are **even**; $N(0, 0, -1)$ and $N(1, 1, -1)$ are **odd** (hence $\ge 1$).
   - $N(0, 1, h) = N(1, 0, h)$ for $h \in \{+1, -1\}$, and $N(0, 1, +1) + N(0, 1, -1) = (q + 1)/2 - N(0, 0, +1) - N(0, 0, -1)$ is $\text{odd} - \text{odd} = \text{even}$, so $N(0, 1, +1)$ and $N(0, 1, -1)$ share the **same parity**.
   - Moreover $t \in G(0, 1, +1)$ and $-t \in G(1, 0, +1)$, so $N(0, 1, +1) = N(1, 0, +1) \ge 1$.

   Set $(d_0, d_1) := (1, 1)$ if $N(0, 1, +1)$ is odd, and $(d_0, d_1) := (1, -1)$ if $N(0, 1, +1)$ is even. Prescribe the sum $S(j, k, h) = \sum_{z \in G(j, k, h)} e_z$ on each cell by:

   | Cell $(j, k)$ | Target $S(j, k, +1)$ | Target $S(j, k, -1)$ |
   |---|---:|---:|
   | $(j, j)$ (diagonal) | $0$ | $d_j$ |
   | $(j, k)$, $j \ne k$ (off-diagonal) | $1 + (d_k - d_j)/2$ | $-(d_j + d_k)/2$ |

   In every cell, $N(j, k, h) + S(j, k, h)$ is even and $|S(j, k, h)| \le N(j, k, h)$:
   - On diagonal cells, $|0| \le N(j, j, +1)$ and $|d_j| = 1 \le N(j, j, -1)$ since $N(j, j, -1)$ is odd.
   - In the **odd off-diagonal branch** ($d_0 = d_1 = 1$), $N(0, 1, -1) = N(1, 0, -1)$ is also odd, hence $\ge 1$, satisfying $|-1| \le N$ while $|+1| \le N(0, 1, +1)$.
   - In the **even off-diagonal branch** ($d_0 = 1, d_1 = -1$), $N(0, 1, +1) = N(1, 0, +1) \ge 2$ (nonempty and even), satisfying $|S(0, 1, +1)| = 0$ and $|S(1, 0, +1)| = 2 \le N(1, 0, +1)$, while $S(0, 1, -1) = S(1, 0, -1) = 0$ is valid even if $N(0, 1, -1) = 0$.

   Setting $e_z = +1$ on the first $(N + S)/2$ elements of each $G(j, k, h)$ and $-1$ on the rest gives, for each fixed $j \in \{0, 1\}$, $\sum_{z \in D} a_{U_{1 - j}}(z) = d_j + (1 - d_j) = 1$, and for each fixed $k \in \{0, 1\}$, $\sum_{z \in D} a_{V_{1 - k}}(z) = -d_k + (1 + d_k) = 1$. Theorem 2.2 now yields $F(2q; q, q) \ge q^2$. $\square$

### 3.4 Supplementary Note: Exploratory $\mathrm{SL}(2, q)$ Second-Moment Sketch

*(Supplementary / exploratory note; not used by any main theorem, and no separate derivation script or search replay data is shipped in this repository.)* An alternative heuristic/probabilistic route to Theorem 3.1 pairs $Q_1(a, b) = a^2 - db^2$ with $Q_2(v) = Q_1(g v)$ for a uniform random $g \in \mathrm{SL}(2, q)$ and tracks the 8 projectively invariant cell counts $c_0(g), \dots, c_7(g)$ of $\rho_g([v]) = \eta_4(Q_1(gv)/Q_1(v))$. Computing the second moment over $\mathrm{SL}(2, q)$ sketches
$$\sum_{i = 0}^7 \mathrm{Var}_{\mathrm{SL}(2, q)}(c_i(g)) = \frac{(q + 1)(5q + 1)}{8q}, \qquad \mu = \mathbb{E}[c_i(g)] = \frac{q + 1}{8},$$
which via Chebyshev's inequality and a margin-coupled variance bound ($\sum (c_i - \mu)^2 \ge \frac{8}{5}\mu^2$ whenever any cell vanishes) suggests existence for $q \ge 25$, leaving $q \in \{5, 9, 13, 17\}$. The deterministic base-field reflection proof in Sections 3.1-3.3 is completely self-contained, formalized in Lean 4, and strictly preferable for both witness generation and formal verification because it avoids any search over block certificates, requires zero probabilistic averaging, and uses zero extension fields.

---

## 4. Elementary Near-Quadratic and Universal $n/2$ Bounds via Binary Digit Clearing (Zero PNT)

We next lift Theorem 3.1 from prime powers $q \equiv 1 \pmod 4$ to **every** order $n = 2r \equiv 2 \pmod 4$ ($r \ge 1$ odd) using zero prime number theory and zero analytic number theory.

### 4.1 Checkerboard Border Extension and Unified Doubled Conference Matrices

**Lemma 4.1 (Unified Doubled Conference Hadamard Matrix).** *Let $Q$ be any odd prime power and let $C$ be the $(Q + 1) \times (Q + 1)$ determinant conference matrix of Lemma 2.1. Setting $A = C + I$ and $B = C - I$, the $2(Q + 1) \times 2(Q + 1)$ matrix*
$$H = \begin{pmatrix} A & B \\ B^T & -A^T \end{pmatrix}$$
*has all entries in $\{-1, +1\}$ and satisfies $H^T H = H H^T = 2(Q + 1) I$ directly over $\mathbb{Z}$.*

*Proof.* Since $C$ has zero diagonal and $\pm 1$ off-diagonal entries, $A$ and $B$ have entries in $\{-1, +1\}$. Direct block multiplication over $\mathbb{Z}$ gives:
- $(1, 1)$ block: $A^T A + B B^T = (C^T + I)(C + I) + (C - I)(C^T - I) = C^T C + C C^T + 2I = 2(Q + 1)I$;
- $(1, 2)$ block: $A^T B - B A^T = (C^T + I)(C - I) - (C - I)(C^T + I) = C^T C - C C^T = Q I - Q I = 0$;
- $(2, 2)$ block: $B^T B + A A^T = C^T C + C C^T + 2I = 2(Q + 1)I$.
The identity holds uniformly for both $Q \equiv 1 \pmod 4$ ($C^T = C$) and $Q \equiv 3 \pmod 4$ ($C^T = -C$). $\square$

The following border-padding mechanism is an application of the Hadamard checkerboard border-embedding theorem of **Britz, Cavenagh, Mammoliti, and Wanless (2020, Theorem 23 and Corollary 24)**.

**Lemma 4.2 (Checkerboard Border Tiling; cf. Britz et al., 2020, Theorem 23 / Corollary 24).** *Suppose $q \le r$ are positive odd integers, $F(2q) \ge k$, and the border tile count $T = r^2 - q^2$ (automatically divisible by $8$) writes as a sum $T = h_1 + \dots + h_s$ of Hadamard orders $h_i \ge k$ (with $s = 0$ if $T = 0$). Then $F(2r) \ge k$.*

*Proof.* Embed the $k$ orthogonal $2q \times 2q$ sign squares into the top-left $2q \times 2q$ block of a $2r \times 2r$ grid. The complement partitions cleanly into $T = r^2 - q^2$ aligned $2 \times 2$ tiles. Stack the first $k$ columns of the Hadamard matrices $H_{h_1}, \dots, H_{h_s}$ vertically into a $T \times k$ sign matrix $M$ with $M^T M = T I_k$. In square $j \in \{1, \dots, k\}$, fill tile $t \in \{1, \dots, T\}$ with $M_{t, j} \begin{pmatrix} +1 & -1 \\ -1 & +1 \end{pmatrix}$. Every tile has zero row and column sums, preserving exact balance, and for $j_1 \ne j_2$ the border contributes $4 \sum_{t = 1}^T M_{t, j_1} M_{t, j_2} = 0$ to the Frobenius inner product. $\square$

### 4.2 The Binary Digit-Clearing Theorem (`MOFS.clear_bits`)

**Theorem 4.3 (Elementary Near-Quadratic and Universal $n/2$ Bounds -- Zero PNT).** *For every positive odd integer $r$ (equivalently, every $n = 2r \equiv 2 \pmod 4$, $n \ge 2$):*
$$F(2r; r, r) \ge \max\!\left(r,\; \left\lfloor \frac{r^2}{25 + 10 \lfloor \log_2 r \rfloor} \right\rfloor\right).$$

*Proof.* We first establish the **integer specification**: if $k \ge 1$, $d \ge 0$, $r$ is odd, $k \le 8 \cdot 2^d$, and $(25 + 5d) k \le r^2$, then $F(2r) \ge k$.

Replace $d$ by the least nonnegative integer with $k \le 8 \cdot 2^d$, and let $q = 5^a$ ($a \ge 1$) be the least positive power of $5$ with $q^2 \ge k$. Since $25^{a - 1} < k$ (for $a \ge 2$) and $25 \le 25k$ (for $a = 1$), we have $k \le q^2 \le 25k \le r^2$, so $q \le r$ and $T = r^2 - q^2 \ge 5dk$ is a nonnegative multiple of $8$. Because $5^a \equiv 1 \pmod 4$ is a prime power, Theorem 3.1 supplies $F(2q) \ge q^2 \ge k$.

For each bit index $0 \le i < d$, let $c_i \ge 1$ be the least positive integer such that
$$H_i := 2^i \cdot 4(5^{c_i} + 1) \ge k.$$
By Lemma 4.1 applied to $Q = 5^{c_i}$ and repeated tensoring with $H_2$, $H_i$ is an elementary Hadamard order. Since $5^{c_i} \equiv 1 \pmod 4$, we have $4(5^{c_i} + 1) \equiv 8 \pmod{16}$, so $H_i = 8 \cdot 2^i \cdot (\text{odd})$. Moreover, $H_i < 5k$: if $c_i > 1$, minimality gives $2^i \cdot 4(5^{c_i - 1} + 1) < k$ and $5^{c_i} + 1 < 5(5^{c_i - 1} + 1)$; if $c_i = 1$, minimality of $d$ gives $8 \cdot 2^i < k$, whence $H_i = 24 \cdot 2^i < 3k < 5k$.

Now clear the binary digits of $T / 8$ from $i = 0$ to $d - 1$: maintain a residual $R_i$ divisible by $8 \cdot 2^i$ with $R_0 = T \ge 5dk$. If $R_i / (8 \cdot 2^i)$ is odd, subtract $H_i$ once; otherwise subtract $0$. Then $R_{i + 1}$ is divisible by $8 \cdot 2^{i + 1}$ and $R_{i + 1} \ge R_i - 5k \ge 5(d - i - 1)k \ge 0$. After $d$ steps, $R_d \ge 0$ is divisible by the Sylvester Hadamard order $8 \cdot 2^d \ge k$, so $R_d$ is tiled by copies of $H_{8 \cdot 2^d}$. Lemma 4.2 gives $F(2r) \ge k$.

- **Near-quadratic bound:** Set $\ell = \lfloor \log_2 r \rfloor$ and $d = 2\ell$. Then $r^2 < 4 \cdot 2^{2\ell} = 4 \cdot 2^d$, so $k = \lfloor r^2 / (25 + 10\ell) \rfloor$ satisfies both $k \le 8 \cdot 2^d$ and $(25 + 5d) k \le r^2$ whenever $k \ge 1$ (and $k = 0$ is trivial).
- **Universal linear bound $F(2r) \ge r$ from $r = 1$:** Set $k = r$. For $41 \le r \le 64$, $d = 3$ satisfies $r \le 64$ and $(25 + 15) r = 40 r < r^2$. For $r \ge 65$, the least $d \ge 4$ with $r \le 8 \cdot 2^d$ satisfies $r > 8 \cdot 2^{d - 1} \ge 25 + 5d$ (by induction starting at $64 \ge 45$), so $(25 + 5d) r \le r^2$. For $5 \le r \le 39$, the exact binary digit-clearing orders suffice directly:
  - $r \in \{5, 7\}$: $q = 5$, final Sylvester $8$ ($T = 0, 24$).
  - $r \in \{9, \dots, 15\}$: $q = 5$, $H_0 = 24$, Sylvester $16$ ($T \ge 56$).
  - $r \in \{17, \dots, 23\}$: $q = 5$, $H_0 = 24, H_1 = 48$, Sylvester $32$ ($T \ge 264$).
  - $r = 25$: $q = 5$, $H_0 = 104, H_1 = 48$, Sylvester $32$ ($T = 600$).
  - $r = 27$: $q = 25$, $T = 104 = 4(5^2 + 1)$ directly.
  - $r \in \{29, 31\}$: $q = 25$, $H_0 = 104, H_1 = 48$, Sylvester $32$ ($T \ge 216$).
  - $r \in \{33, \dots, 39\}$: $q = 25$, $H_0 = 104, H_1 = 48, H_2 = 96$, Sylvester $64$ ($T \ge 464$).
  Finally, $r = 1$ ($n = 2$) uses the single $2 \times 2$ checkerboard, and $r = 3$ ($n = 6$) uses three explicit balanced orthogonal $6 \times 6$ squares (or Britz et al., 2020, $F(6) = 17$). $\square$

---

## 5. Uniform Quadratic Asymptotic Theorem ($\liminf F(n)/n^2 \ge 1/16$)

To remove the $\log n$ factor and obtain the uniform quadratic asymptotic constant $1/16$ across all $n \equiv 2 \pmod 4$, we combine Theorem 3.1, Lemma 4.1, and analytic prime distribution theorems.

**Theorem 5.1 (Uniform Quadratic Asymptotic Lower Bound).**
$$\liminf_{\substack{n \to \infty \\ n \equiv 2 \pmod 4}} \frac{F(n; n/2, n/2)}{n^2} \ge \frac{1}{16}.$$

*Proof.* Fix any real constant $0 < c < 1/2$, and write $n = 2m$ with $m$ odd sufficiently large. Let $p$ be the largest prime with $p \le \sqrt{c m}$, and set $q = p^2$. By the Prime Number Theorem, $p = (1 + o(1)) \sqrt{cm}$, hence $q = (c + o(1)) m$. For $m \ge 9/c$, $p \ge 3$ is an odd prime, so $q = p^2 \equiv 1 \pmod 4$ is a prime power with $q < m$, and Theorem 3.1 gives $F(2q) \ge q^2$.

The border tile count $T = m^2 - q^2$ is divisible by $8$ (as $m^2 \equiv q^2 \equiv 1 \pmod 8$), so $T/2 \equiv 0 \pmod 4$ and $N := T/2 - 3$ is an odd integer tending to $\infty$. By the theorem of Matomaki, Maynard, and Shao (2017, *Proc. London Math. Soc.* 115, Theorem 1.1), for any fixed $\theta \in (11/20, 1)$ every sufficiently large odd integer $N$ writes as a sum of three primes
$$N = p_1 + p_2 + p_3, \qquad |p_i - N/3| \le N^\theta = o(N).$$
Since $p_i = N/3 + o(N) \to \infty$, every $p_i \ge 3$ is an odd prime for large $m$. Regardless of the residue of $p_i \pmod 4$, Lemma 4.1 produces a Hadamard matrix $H_i$ of order $h_i = 2(p_i + 1)$. These three orders sum to
$$h_1 + h_2 + h_3 = 2(p_1 + p_2 + p_3 + 3) = 2(N + 3) = T,$$
and each satisfies
$$h_i = \frac{T}{3} + o(T) = \left(\frac{1 - c^2}{3} + o(1)\right) m^2 > (c^2 + o(1)) m^2 = q^2$$
for all sufficiently large $m$, because $(1 - c^2)/3 > c^2 \iff 4 c^2 < 1 \iff c < 1/2$. Applying Lemma 4.2 yields $F(2m) \ge q^2$, so
$$\liminf_{\substack{m \to \infty \\ m \text{ odd}}} \frac{F(2m)}{(2m)^2} \ge \frac{c^2}{4}.$$
Taking the supremum over $0 < c < 1/2$ yields $\liminf F(n)/n^2 \ge 1/16$. $\square$

*Scope of Formalization for Theorem 5.1:* In our Lean 4 library (`lean/MOFS/ElementaryAsymptotics.lean`), the theorem `MOFS.mofs_three_primes_quadratic_padding` formally proves the exact deterministic 3-prime padding reduction (given odd primes $p, p_1, p_2, p_3$ with $m^2 - p^4 = 2(p_1 + p_2 + p_3 + 3)$ and $2(p_i + 1) \ge p^4$, deduce $F(2m) \ge p^4$) with zero custom axioms, while the analytic prime-existence inputs (the Prime Number Theorem and Matomaki-Maynard-Shao, 2017) remain on paper.

### 5.1 Optional Zulauf 4-Prime Alternative (Paley Type I Only)

*(Optional remark independent of the three-prime proof of Theorem 5.1 above.)* If one restricts solely to classical Paley Type I Hadamard orders $h = p + 1$ ($p \equiv 3 \pmod 4$ prime), an unconditional $\Omega(n^2)$ lower bound also follows from Zulauf (1962-1964, *Compositio Mathematica* 15, pp. 64-69, formula (2)) with $s = 4$ and $s = 3$ in residue class $3 \pmod 4$: for $N = T - 4 \equiv 0 \pmod 4$ large, the number of ordered quadruples $(p_1, p_2, p_3, p_4)$ of primes $\equiv 3 \pmod 4$ summing to $N$ is at least $c_4 N^3 / (\log N)^4$, whereas fixing any single prime $p \le \delta N$ leaves an admissible ternary total $N - p \equiv 1 \pmod 4$ of order $N$ with at most $C_3 N^2 / (\log N)^3$ representations; summing over $p \le \delta N$ (at most $C' \delta N / \log N$ primes) and all four coordinates removes at most $4 C_3 C' \delta N^3 / (\log N)^4$ quadruples. Choosing a fixed $\delta > 0$ small enough that $4 C_3 C' \delta < c_4$ guarantees a representation with all four primes satisfying $p_i > \delta N \ge \delta T / 2$ for sufficiently large $T$. Now fix $\eta > 0$ with $\eta^2 \le \delta / (2 + \delta)$ (equivalently $\eta^2 \le \frac{\delta}{2}(1 - \eta^2)$) and choose $q = 5^a$ to be the largest power of $5$ satisfying $q \le \eta r$. Then $q > \eta r / 5$ and $T = r^2 - q^2 \ge (1 - \eta^2) r^2$, which simultaneously ensures $q = \Omega(r)$ and
$$q^2 \le \eta^2 r^2 \le \frac{\delta}{2}(1 - \eta^2) r^2 \le \frac{\delta T}{2} < p_i + 1 = h_i$$
for all four Paley Type I borders, yielding $F(2r) \ge q^2 = \Omega(r^2) = \Omega(n^2)$ by Lemma 4.2. Theorem 5.1 is quantitatively stronger because it achieves the explicit constant $1/16$ and avoids prime residue classes altogether via Lemma 4.1.

---

## 6. Verified Witness Suite, Explicit Constant Floors, and $q \equiv 3 \pmod 4$ Discussion

### 6.1 15-Order Verified Witness Suite (9 New Direct World Records $q = 17..41$)

Our deterministic zero-dependency generator (`verification/generate_all.py`) produces 15 direct $k = q^2$ binary MOFS witnesses across all odd prime powers $q \le 41$, totaling **$3{,}895{,}752$** verified unordered pairs:
- **1 small illustrative companion witness ($q = 3$, $n = 6$, $k = 9$):** Included strictly as a small companion example of the translation family; it is **not** a record since $F(6) = 17 > 9$ (Britz et al., 2020; Bodkin and Wanless, 2024, Theorem 6.2).
- **5 prior `v1.0.0` baseline witnesses ($q \in \{5, 7, 9, 11, 13\}$, $k = 25..169$):** Matching the orders first publicly disclosed in `https://github.com/waydelyle/binary-mofs-order-2mod4-169` (`v1.0.0`, DOI `10.5281/zenodo.25771098`, published 2026-12-29 22:13 UTC). (Note that at $q = 5, n = 10$, the public non-peer-reviewed Lean 4 disclosure `12fn/open-math-progress`, commit `4247efc7`, 2026-12-20, proved $39$ binary MOFS, exceeding our baseline size $25$.)
- **9 genuinely new direct world-record witnesses ($q \in \{17, 19, 23, 25, 27, 29, 31, 37, 41\}$, $k = 289..1{,}681$):** Led by $F(82; 41, 41) \ge 1{,}681$ ($1{,}412{,}040$ verified pairs; $9.95\times$ the `v1.0.0` direct maximum $169$ and $42.0\times$ the prior peer-reviewed bound $40$). At the composite prime powers $q = 25$ ($n = 50, k = 625$) and $q = 27$ ($n = 54, k = 729$), combining Rahim and Cavenagh (2023) at $p = 23$ ($22$ squares of order $46$) with Britz et al. (2020, Lemma 22 with $\lambda^* = 6, 10$ giving arrays of widths $23, 39$, where $4\lambda^* = 24, 40$ divide $b(n-b) = 96, 200$, and Theorem 23 borders with $b = 2, 4$) implies at least $22$ squares, giving **$28.4\times$** ($625/22$) and **$33.1\times$** ($729/22$) against the best implied peer-reviewed lower bound (while $17$ is the standalone Britz et al. Theorem 25 floor).

For all 8 orders with $q \equiv 1 \pmod 4$ ($5, 9, 13, 17, 25, 29, 37, 41$), the generator executes the base-field Quartic Reflection construction (Theorem 3.1) directly over $\mathbb{F}_q$ (avoiding any search over block certificates, while scanning base-field elements deterministically for $d, c, t$ and branching on cell parity). For the 7 orders with $q \equiv 3 \pmod 4$ ($3, 7, 11, 19, 23, 27, 31$), it deterministically reconstructs the verified Singer-orbit certificates. In Table 6.1 below, the **Implied Peer-Rev.** column records the best implied peer-reviewed lower bound prior to our `v1.0.0` release: $\max(17, p - 1)$ for odd primes $p$ (Britz et al., 2020, Theorem 25 and Rahim and Cavenagh, 2023), $17$ at $q = 9$ ($n = 18$, standalone Britz et al. Theorem 25 floor), and $22$ at $q = 25, 27$ ($n = 50, 54$, implied by combining Rahim and Cavenagh at $p = 23$ with Britz et al. Lemma 22 and Theorem 23 borders at $b = 2, 4$; standalone Britz floor $17$). Every serialized witness file is verified by the standalone C++20 verifier `verification/verify_mofs.cpp` across exact line count ($k n$), row width ($n$), `{0, 1}` alphabet, exact row and column margins ($n/2$ zeros and $n/2$ ones), pairwise distinctness, and exact joint pair counts `(00, 01, 10, 11) == n^2 / 4` across all $3{,}895{,}752$ unordered pairs (and deterministic regeneration reproduces every file byte-for-byte with matching `SHA256SUMS` digests):

| $q$ | $n = 2q$ | $k = q^2$ | Unordered Pairs | Status | Method | Key Parameters | Implied Peer-Rev. | Ratio vs Implied | Ratio vs v1.0.0 ($k/169$) | SHA-256 Prefix |
|---:|---:|---:|---:|---|---|---|---:|---:|---:|---|
| 3 | 6 | 9 | 36 | Companion ($< 17 = F(6)$) | Singer cert | $g^2 = 1 + g$ | 17 | $0.53\times$ | $0.05\times$ | `cbcd972353e3` |
| 5 | 10 | 25 | 300 | Prior `v1.0.0` baseline | Quartic Refl | $d=2, c=1, i_0=2, (A,B)=(-2,1)$ | 17 | $1.5\times$ | $0.15\times$ | `1d1ab0d5e7dd` |
| 7 | 14 | 49 | 1,176 | Prior `v1.0.0` baseline | Singer cert | $g^2 = 2 + 2g$ | 17 | $2.9\times$ | $0.29\times$ | `66a883bb57ac` |
| 9 | 18 | 81 | 3,240 | Prior `v1.0.0` baseline | Quartic Refl | $3^2$, $d=4, c=3, i_0=6, (A,B)=(0,3)$ | 17 | $4.8\times$ | $0.48\times$ | `c98653529450` |
| 11 | 22 | 121 | 7,260 | Prior `v1.0.0` baseline | Singer cert | $g^2 = 3 + g$ | 17 | $7.1\times$ | $0.72\times$ | `dcd3b1541d27` |
| 13 | 26 | 169 | 14,196 | Prior `v1.0.0` baseline | Quartic Refl | $d=2, c=1, i_0=8, (A,B)=(2,3)$ | 17 | $9.9\times$ | $1.00\times$ | `6087496f2b50` |
| **17** | **34** | **289** | **41,616** | **New world record** | Quartic Refl | $d=3, c=1, i_0=13, (A,B)=(-4,-1)$ | 17 | $17.0\times$ | $1.71\times$ | `c36b2e6ee9a1` |
| **19** | **38** | **361** | **64,980** | **New world record** | Singer cert | $g^2 = 4 + 4g$ | 18 | $20.1\times$ | $2.14\times$ | `a0d1c8e59d0e` |
| **23** | **46** | **529** | **139,656** | **New world record** | Singer cert | $g^2 = 2 + 5g$ | 22 | $24.0\times$ | $3.13\times$ | `d331b7f9b413` |
| **25** | **50** | **625** | **195,000** | **New world record** | Quartic Refl | $5^2$, $d=5, c=1, i_0=2, (A,B)=(4,3)$ | 22 | $28.4\times$ | $3.70\times$ | `a47076c45f6f` |
| **27** | **54** | **729** | **265,356** | **New world record** | Singer cert | $3^3$, $g^2 = 6 + 5g$ | 22 | $33.1\times$ | $4.31\times$ | `c35921c27426` |
| **29** | **58** | **841** | **353,220** | **New world record** | Quartic Refl | $d=2, c=4, i_0=12, (A,B)=(-2,5)$ | 28 | $30.0\times$ | $4.98\times$ | `a0a8fc20f72c` |
| **31** | **62** | **961** | **461,280** | **New world record** | Singer cert | $g^2 = 7 + g$ | 30 | $32.0\times$ | $5.69\times$ | `f3a67f2c7ff6` |
| **37** | **74** | **1,369** | **936,396** | **New world record** | Quartic Refl | $d=2, c=4, i_0=31, (A,B)=(6,1)$ | 36 | $38.0\times$ | $8.10\times$ | `0cb8e9e53354` |
| **41** | **82** | **1,681** | **1,412,040** | **New world record** | Quartic Refl | $d=3, c=1, i_0=9, (A,B)=(-4,5)$ | 40 | **$42.0\times$** | **$9.95\times$** | `a314bf6465c9` |
| **Total** | | | **3,895,752** | **9 new records + 5 prior + 1 companion** | | | | | | **15/15 PASS** |

![Figure 1: Binary MOFS Bounds Landscape and Growth Factor Over Literature](../figures/fig1_mofs_landscape.png)

*Figure 1: Left panel compares prior literature bounds (Britz et al., 2020; Rahim and Cavenagh, 2023; prior `v1.0.0` release `binary-mofs-order-2mod4-169`) against the 15 verified direct $k = q^2$ witnesses (including 9 new direct world records $q = 17..41$ up to $n = 82, k = 1{,}681$), Theorem 3.1 across all $q \equiv 1 \pmod 4$, the explicit $k \ge 961$ ($n \ge 90$) floor, the elementary zero-PNT curve $\max(r, \lfloor r^2 / (25 + 10 \lfloor \log_2 r \rfloor) \rfloor)$, the asymptotic $n^2/16$ bound, and the established peer-reviewed $(n-1)^2 - 1$ upper bound. Right panel charts the multiplicative gain over the best implied peer-reviewed lower bound ($\max(17, p-1)$ for odd primes $p$, $22$ at $q = 25, 27$ via Rahim and Cavenagh at $p = 23$ plus Britz et al. Lemma 22 and Theorem 23 borders at $b = 2, 4$, and $17$ at $q = 9$; reaching $28.4\times$ at $q = 25$, $33.1\times$ at $q = 27$, and $42.0\times$ at $q = 41$) and over the prior `v1.0.0` maximum ($k/169$, reaching $9.95\times$).*

![Figure 2: Algebraic Anatomy of the Base-Field Quartic Reflection at q = 17](../figures/fig2_quartic_reflection_anatomy.png)

*Figure 2: Complete algebraic visualization of the base-field Quartic Reflection construction at $q = 17$ ($n = 34, k = 289$, $N(x, y) = x^2 + xy + 3y^2$, $i_0 = 13$, $(A, B) = (-4, -1)$): (A) the $34 \times 34$ four-block binary seed square; (B) the $\mathrm{PG}(1, 17)$ reflection orbit map with fixed points $(0, \infty)$, swapped pair $(t, -t) = (2, 15)$, and the 8 sign-balancing cells $(j, k, h)$; (C) stacked directional energy $\sum_h b_{h, j}^2 = 2q = 34$ and exact pointwise cross-term cancellation $\sum_h a_{h, j} b_{h, j} = 0$ across all 18 lines of $\mathrm{PG}(1, 17)$.*

### 6.2 Explicit Uniform Constant Floors: $k \ge 841$ ($n \ge 82$) and $k \ge 961$ ($n \ge 90$)

**Theorem 6.1 (Explicit Constant Floors for All $n \equiv 2 \pmod 4$).**
1. *(Theorem-only floor, no $q \equiv 3 \pmod 4$ certificate needed):* For every $n \equiv 2 \pmod 4$ with $n \ge 82$, $F(n; n/2, n/2) \ge 841$.
   *Proof.* At $n = 82$, Theorem 3.1 at $q = 41$ gives $F(82) \ge 1{,}681 \ge 841$. For $n = 2r \ge 86$ ($r \ge 43$ odd), start from Theorem 3.1 at $q = 29$ ($k = 841$) with border $T = r^2 - 841$:
   - $n = 86$ ($T = 1008 = 2(503 + 1)$, $503$ prime, Lemma 4.1);
   - $n = 90$ ($T = 1184 = 16(73 + 1)$, $73$ prime, $H_8 \otimes H_{148}$);
   - $n = 94, 98, 102$ ($T = 1368, 1560, 1760$, each a single Paley Type I order $p + 1$ with $p = 1367, 1559, 1759$ prime);
   - $n \ge 106$ ($T \ge 1968 > 1872$): every multiple of $8$ in the complete Frobenius window $[1872, 2728]$ ($108$ residues modulo $864 = 863 + 1$, max prime $1787$) is a sum of at most two Paley Type I orders $\ge 841$, and repeated addition of $864$ covers all $T \ge 1872$. *(Frobenius window note for Lean 4 alignment: because every odd $r \ge 53$ already has $T = r^2 - 841 \ge 1968 \ge 1936$, the Lean 4 proof `MOFS.pad_841` in `lean/MOFS/Main.lean` reuses the shared Paley window $[1936, 2896]$ of part (2) -- 121 residues modulo $968 = 967 + 1$, max prime $1907$, with every summand $\ge 961 \ge 841$ -- lowered via `Pad.lower`. Both Frobenius windows $[1872, 2728]$ and $[1936, 2896]$ are valid and cover all $T \ge 1968$.)* $\square$
2. *(Certificate-assisted floor):* For every $n \equiv 2 \pmod 4$ with $n \ge 90$, $F(n; n/2, n/2) \ge 961$.
   *Proof.* Start from the kernel-verified $q = 31$ seed ($F(62) \ge 961$) with border $T = r^2 - 961$ ($r \ge 45$ odd):
   - $n = 90, 98, 106$: single Paley Type I orders $T = 1064, 1440, 1848$ ($p = 1063, 1439, 1847$ prime);
   - $n = 94, 102$: $T = 1248 = 4(311 + 1)$ and $T = 1640 = 4(409 + 1)$ ($311, 409$ prime, $H_2 \otimes H_{2(p+1)}$);
   - $n \ge 110$ ($T \ge 2064 > 1936$): every multiple of $8$ in the complete window $[1936, 2896]$ ($121$ residues modulo $968 = 967 + 1$, max prime $1907$) is a sum of at most two Paley Type I orders $\ge 961$, and repeated addition of $968$ covers all $T \ge 1936$. $\square$

### 6.3 Reconciling $q \equiv 3 \pmod 4$ with Xia-Liu (1996) and Leung-Ma-Schmidt (2006; preprint 2005)

In the classical 4-SDS and Hadamard literature, infinite families of $4\text{-}\{q^2; q(q-1)/2; q(q-2)\}$ supplementary difference sets and regular Hadamard matrices of order $4q^2$ **do** exist for subfamilies of $q \equiv 3 \pmod 4$: notably **Xia and Liu (1996, *JSPI* 51, 283-291)** for prime powers $q \equiv 3 \pmod 8$ and **Leung, Ma, and Schmidt (2006, *JCTA* 113, 822-838; preprint 2005, Theorem 20)** for primes $p \equiv 7 \pmod{16}$ satisfying additional Jacobi-sum conditions (the congruence $p \equiv 7 \pmod{16}$ alone is not sufficient for their order-$4p^2$ conclusion; see also Xia, Xia, Seberry, and Zuo, 2005; Xia, Xia, and Seberry, 2007; T. Xia, Zuo, M. Xia, and Seberry, 2023).

Crucially, however, constructing a 4-SDS only satisfies Hypotheses (1)-(4) of Theorem 2.2 (autocorrelation balance); lifting a 4-SDS to a balanced binary MOFS$(2q; q, q)$ requires *additionally* satisfying the **4-direction margin-matching condition (Hypothesis 5)**, namely four distinct projective directions $(r_0, r_1, c_0, c_1)$ forming a $2 \times 2$ matching cycle across the four blocks. For $q \equiv 3 \pmod 4$, three structural obstructions arise when attempting to combine SDS energy with Hypothesis 5:
1. **Sum-of-two-squares obstruction:** Splitting the four blocks into two energy-balanced pairs (as in our $q \equiv 1 \pmod 4$ reflection) requires either $q$ (with $q \equiv 3 \pmod 4$) or $2q$ (with $2q \equiv 6 \pmod 8$) to be a sum of two integer squares, which is impossible for every $q \equiv 3 \pmod 4$.
2. **Character-order obstruction:** Because $4 \mid (q + 1)$, restricting a multiplicative character $\psi$ of $\mathbb{F}_{q^2}^\times$ to $\mathbb{F}_q^\times$ raises generator values to the power $q + 1$; hence any $\psi$ whose restriction equals the quadratic character $\chi$ (of order $2$) must have order divisible by $2^{1 + v_2(q + 1)} \ge 8$ under the standard 2-adic valuation $v_2$ (never $4$), precluding simple quartic $\{-1, 0, +1\}$ Singer eigenmodes.
3. **Quaternion $Q_8$ energy vs. 4-cycle matching (exploratory computational note):** While $Q_8 = \{\pm E, \pm I, \pm J, \pm K\} \subset \mathrm{SL}(2, q)$ acts freely via $V_4 = Q_8/\{\pm E\}$ on $\mathrm{PG}(1, q)$ and reduces the energy equations to $m = (q + 1)/4$ quaternion-norm equations $|(C_{\mathbb{H}} v)_r|^2 = q$ (yielding certificates at $q = 11, 19, 23, 27$), an exploratory $q = 43$ instance (not shipped in this repository) satisfied the exact quaternion energy condition yet had pairwise matching counts $(0, 0, 22, 22, 0, 0)$ (only two disjoint edges rather than the required 4-cycle).

Whether the Xia-Liu (1996, $q \equiv 3 \pmod 8$) and Leung-Ma-Schmidt (2006; preprint 2005, Theorem 20, $p \equiv 7 \pmod{16}$ with Jacobi-sum conditions) SDS constructions can be systematically equipped with a 4-direction margin-matching cycle remains an interesting open problem. In this work, $q \equiv 3 \pmod 4$ is cleanly scoped to the 7 deterministic Singer-orbit certificates ($q \in \{3, 7, 11, 19, 23, 27, 31\}$), while Theorem 3.1 ($q \equiv 1 \pmod 4$) alone drives Theorems 4.3, 5.1, and 6.1(1).

---

## 7. Strict Inclusion Maximality of All $q^2$-Translation Families

The theorem below is a direct specialization, integer-Bessel alternative proof, and Lean 4 formalization of **Britz, Cavenagh, Mammoliti, and Wanless (2020, `arXiv:1912.08972`, Theorem 4)** and **Jedwab and Popatia (2020, *JCMCC* 116, Theorem 13; `arXiv:2003.03920`)** (see also Cavenagh, Mammoliti, and Wanless, 2021; Bodkin, Cavenagh, and Wanless, 2026) for regular four-block $q^2$-translation families.

**Theorem 7.1 (Strict Inclusion Maximality; direct specialization / integer-Bessel alternative proof and Lean 4 formalization of Britz et al., 2020, Theorem 4 and Jedwab and Popatia, 2020, Theorem 13).** *Let $q$ be any odd integer, and let $\{S^{(v)} : v \in G\}$ be any $q^2$-translation family of balanced mutually orthogonal binary frequency squares of order $2q$ (written in $\{-1, +1\}$ signs) constructed on a fixed $2 \times 2$ partition into four $q \times q$ blocks via regular $G$-actions ($|G| = q^2$) on each block. Then $\{S^{(v)}\}$ is strictly inclusion-maximal: no additional balanced binary frequency square $T \in \{-1, +1\}^{2q \times 2q}$ can be orthogonal to every $S^{(v)}$.*

*Proof.* Because $G$ acts regularly on each $q \times q$ block, summing $S^{(v)}$ over all $v \in G$ visits every entry of block $(i, j)$ once per cell, so $\sum_{v \in G} S^{(v)}$ is constant on each block. Since every row and column of every $S^{(v)}$ sums to $0$, the four block constants must take the checkerboard form $(\sigma, -\sigma, -\sigma, \sigma)$, i.e.,
$$\sum_{v \in G} S^{(v)} = \sigma W, \qquad W = \begin{pmatrix} +J_q & -J_q \\ -J_q & +J_q \end{pmatrix},$$
where $\sigma = \sum_{(a, b) \in \text{block }(0, 0)} S^{(0)}_{a, b}$ is the top-left block sum of the seed square. Taking squared Frobenius norms and using pairwise orthogonality of $\{S^{(v)}\}$ yields
$$4q^2 \sigma^2 = \|\sigma W\|_F^2 = \sum_{v \in G} \|S^{(v)}\|_F^2 = q^2 (4q^2) = 4q^4 \implies |\sigma| = q.$$
Now suppose $T \in \{-1, +1\}^{2q \times 2q}$ is any balanced square orthogonal to every $S^{(v)}$. By row and column balance of $T$, its four block sums are $(w, -w, -w, w)$ where $w = \sum_{\text{block }(0,0)} T_{a, b}$. Then
$$0 = \sum_{v \in G} \langle T, S^{(v)} \rangle = \sigma \langle T, W \rangle = 4 \sigma w = \pm 4 q w \implies w = 0.$$
Contradiction: $w$ is the sum of $q^2$ (odd) entries in $\{-1, +1\}$, so $w$ is odd and cannot vanish. $\square$

Theorem 7.1 explains why surpassing $k = q^2$ (such as Britz et al.'s $F(6) = 17 > 9$ at $n = 6$, where $|\sigma| \in \{1, 3\}$ and $\sum \sigma^2 = 49 < 81$) strictly requires breaking single-orbit regular translation symmetry.

---

## 8. Lean 4.36.0 + Mathlib Formalization and Verification Ledger

The library in `lean/` provides a **Lean 4.36.0 + Mathlib formalization of the infinite quadratic binary MOFS family and uniform lower bounds** (distinct from the earlier December 20, 2026 public non-peer-reviewed Lean 4 + Mathlib repository `12fn/open-math-progress`, commit `4247efc7`, which proves existence of 39 binary MOFS at order 10 and orders $10 + 4b$, and situated alongside prior Lean Paley, Hadamard, and SDS formalizations in `google-deepmind/formal-papers`, `PaperLib/Combinatorics/HadamardMatrix/`).

All six Lean modules (`MOFS.Defs`, `MOFS.Translation`, `MOFS.QuarticReflection`, `MOFS.HadamardBorder`, `MOFS.ElementaryAsymptotics`, `MOFS.Main`) compile cleanly under **Lean 4.36.0** with Mathlib (`lake --wfail build`, 0 errors, 0 warnings), pass kernel replay (`lake env leanchecker` 6/6 modules), and pass full axiom verification (`lean/Audit.lean`, 320 declarations audited). Static source inspection confirms `0` occurrences of `sorry`, `admit`, `native_decide`, `axiom `, `unsafe `, `implemented_by`, `extern `, `csimp`, `Lean.ofReduceBool`, or `Lean.trustCompiler`. Every audited theorem depends strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

**Explicit formalization boundary:** The table below enumerates the exact theorems formalized in Lean 4. Explicitly excluded from Lean 4 (remaining on paper) are the Prime Number Theorem, the Matomaki-Maynard-Shao (2017) theorem on sums of three almost-equal primes, and the analytic $\liminf_{n \equiv 2 \pmod 4} F(n)/n^2 \ge 1/16$ limiting step of Theorem 5.1. Furthermore, the 15 serialized witness files in `witnesses/` sit at the **finite witness verification tier** (verified independently by `verification/verify_mofs.cpp`, rather than kernel-checked in Lean, aside from the separate `Seed31.seed` certificate inside `MOFS/Main.lean`).

| Lean 4 Declaration (`MOFS.*`) | Mathematical Result | Source File | Axioms Used |
|---|---|---|---|
| `exists_nonsquare_disc` | Lemma 3.2 ($f(x) = x + d/x$ discriminant existence) | `lean/MOFS/Defs.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `clear_bits` | Binary digit-clearing budget induction | `lean/MOFS/Defs.lean` | `propext`, `Quot.sound` |
| `exists_mofs_field_mod4_eq1` | Theorem 3.1 (arbitrary finite field `card F % 4 = 1`) | `lean/MOFS/QuarticReflection.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `exists_mofs_prime_power_mod4_eq1` | Theorem 3.1: $F(2q; q, q) \ge q^2$ for all prime powers $q \equiv 1 \pmod 4$ | `lean/MOFS/QuarticReflection.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `mofs_border_extension` | Lemma 4.2: Hadamard/Paley checkerboard border padding | `lean/MOFS/HadamardBorder.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `exists_mofs_near_quadratic_all_two_mod_four` | Theorem 4.3: $F(2r) \ge \lfloor r^2 / (25 + 10 \lfloor \log_2 r \rfloor) \rfloor$ (zero PNT) | `lean/MOFS/ElementaryAsymptotics.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `exists_mofs_half_n_all_two_mod_four` | Theorem 4.3: $F(n) \ge n/2$ for all $n \ge 2$, $n \equiv 2 \pmod 4$ | `lean/MOFS/ElementaryAsymptotics.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `mofs_three_primes_quadratic_padding` | Deterministic 3-prime padding reduction for Theorem 5.1 (PNT, MMS17, and $\liminf$ remain on paper) | `lean/MOFS/ElementaryAsymptotics.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `Seed31.seed` | Kernel-verified `ZMod 31` certificate: $F(62; 31, 31) \ge 961$ | `lean/MOFS/Main.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `exists_mofs_floor_841` | Theorem 6.1(1): $F(n) \ge 841$ for all $n \ge 82$, $n \equiv 2 \pmod 4$ (reuses shared `[1936, 2896]` window via `Pad.lower`) | `lean/MOFS/Main.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `exists_mofs_floor_961` | Theorem 6.1(2): $F(n) \ge 961$ for all $n \ge 90$, $n \equiv 2 \pmod 4$ | `lean/MOFS/Main.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `regular_maximal` / `mofs_translation_maximal` / `no_binary_extension` | Theorem 7.1: General cellwise orbit-sum statement (`regular_maximal`) and additive commutative group / Boolean specializations (`mofs_translation_maximal`, `no_binary_extension`) of Britz et al. (2020, Thm 4) and Jedwab and Popatia (2020, Thm 13) | `lean/MOFS/Translation.lean` | `propext`, `Classical.choice`, `Quot.sound` |

At the finite witness verification tier, all 15 serialized witness files (`witnesses/mofs_q3_n6_k9.txt` through `witnesses/mofs_q41_n82_k1681.txt`, totaling `3,895,752` unordered pairs) are independently verified by `verification/verify_mofs.cpp` (compiled with `clang++ -std=c++20 -O3 -Wall -Wextra -Werror`, 0 warnings), with 6/6 hostile negative controls (1-bit flip, 4-bit margin-preserving rectangle flip, duplicate square, invalid character, truncated file, bad row width) strictly rejected.

---

## 9. Supplementary / Exploratory Notes on Structural Obstructions for Future Work

*(Supplementary / exploratory notes. Items 1-3, 6, 8, and 9 are elementary algebraic obstructions; items 4, 5, and 7 summarize exploratory computational observations for which no search replay logs or $q = 43$ witness are shipped in this repository.)* To guide future efforts on $q \equiv 3 \pmod 4$ and on surpassing the $k = q^2$ translation barrier, we summarize nine obstructions:

1. **Extending any $q^2$-translation family to $k \ge q^2 + 1$ (impossible, Theorem 7.1):** The block sum $w$ of any orthogonal balanced square must satisfy $4qw = 0$, contradicting oddness of $w$ ($q^2$ signs).
2. **Two-block energy-balanced decomposition for $q \equiv 3 \pmod 4$ (impossible):** Requires either $q$ (with $q \equiv 3 \pmod 4$) or $2q$ (with $2q \equiv 6 \pmod 8$) to be a sum of two integer squares.
3. **Coincident row/column directions ($r_0 = r_1$, $c_0 = c_1$) for $q \equiv 3 \pmod 4$ (impossible):** Sum of $2q$ odd squares is $6 \pmod 8 \ne 2q^2 \equiv 2 \pmod 8$.
4. **4-class cyclotomic / negacyclic compression for $q \equiv 3 \pmod 8$ (exploratory computational note, no replay data shipped):** Symbolic check over all 40 odd-weight columns of $(0, a, b, -a)$ found zero symbolic 4-cycles for generic $|a| \ne |b|$.
5. **Quaternion $Q_8$ energy alone does not guarantee 4 matching edges (exploratory computational note, no $q = 43$ witness shipped):** An exploratory $q = 43$ instance had match counts $(0, 0, 22, 22, 0, 0)$ (two disjoint edges, no 4-cycle).
6. **Split-torus quartic character $\eta_4$ on $\mathbb{F}_q^\times$ for $q \equiv 1 \pmod 4$:** Support size $(q - 1)/2$ is always even, contradicting the odd-weight requirement for $\sum a_k = 1$.
7. **Non-radial coordinate-vector product on $\mathbb{F}_3^2$ (exploratory computational note, no replay data shipped):** Search found $110{,}592$ complementary assignments up to global sign and zero matching projections.
8. **Direct border extension from Hadamard order $m \equiv 0 \pmod 4$ to $n \equiv 2 \pmod 4$:** Tile count $T = (n^2 - m^2)/4 \equiv 1 \pmod 4$ is odd, forbidding orthogonal $T \times k$ sign columns for $k \ge 2$.
9. **Single non-radial parabola $\chi(y - x^2) + \delta_{y, x^2}$ or hyperbolic $\chi(xy)$ + axes on $\mathbb{F}_q^2$:** Off-zero Fourier power is $q^2 + q$ off one line, so four copies exceed $4q^2$.

---

## References

1. W. T. Federer, *On the existence and construction of a complete set of orthogonal $F(4t; 2t, 2t)$-squares design*, Annals of Statistics **5**(3) (1977), 561-564.
2. W. de Launey, *On difference matrices, transversal designs, resolvable transversal designs and large sets of mutually orthogonal F-squares*, Journal of Statistical Planning and Inference **16** (1987), 107-125.
3. M. Xia and G. Liu, *An infinite class of supplementary difference sets and Williamson matrices*, Journal of Combinatorial Theory, Series A **58**(2) (1991), 310-317.
4. M. Xia and G. Liu, *A new family of supplementary difference sets and Hadamard matrices*, Journal of Statistical Planning and Inference **51**(3) (1996), 283-291.
5. C. F. Laywine and G. L. Mullen, *Discrete Mathematics Using Latin Squares*, Wiley-Interscience, New York (1998).
6. C. F. Laywine and G. L. Mullen, *A table of lower bounds for the number of mutually orthogonal frequency squares*, Ars Combinatoria **59** (2001), 85-96.
7. K. H. Leung, S. L. Ma, and B. Schmidt, *New Hadamard matrices of order $4p^2$ obtained from Jacobi sums of order 16*, Journal of Combinatorial Theory, Series A **113**(5) (2006; preprint 2005), 822-838 (Theorem 20).
8. M. Xia, T. Xia, J. Seberry, and G. Zuo, *A new method for constructing T-matrices*, Australasian Journal of Combinatorics **32** (2005), 61-78.
9. T. Xia, M. Xia, and J. Seberry, *Some new results of regular Hadamard matrices and SBIBD II*, Australasian Journal of Combinatorics **37** (2007), 117-126.
10. M. Li, Y. Zhang, and B. Du, *Some new results on mutually orthogonal frequency squares*, Discrete Mathematics **331** (2014), 175-187.
11. K. Matomaki, J. Maynard, and X. Shao, *Vinogradov's theorem with almost equal summands*, Proceedings of the London Mathematical Society **115**(2) (2017), 323-347 (arXiv:1610.02017).
12. T. Britz, N. J. Cavenagh, A. Mammoliti, and I. M. Wanless, *Mutually orthogonal binary frequency squares*, Electronic Journal of Combinatorics **27**(3) (2020), #P3.7 (arXiv:1912.08972; Theorem 4, Lemma 22, Theorems 23 and 25, Corollary 24).
13. J. Jedwab and T. Popatia, *A new representation of mutually orthogonal frequency squares*, Journal of Combinatorial Mathematics and Combinatorial Computing (JCMCC) **116** (2020), 287-301 (arXiv:2003.03920; Theorem 13).
14. N. J. Cavenagh, A. Mammoliti, and I. M. Wanless, *Maximal sets of mutually orthogonal frequency squares*, Designs, Codes and Cryptography **89** (2021), 525-558 (arXiv:2009.03475).
15. F. Rahim and N. J. Cavenagh, *Mutually orthogonal frequency rectangles*, Discrete Mathematics **346**(12) (2023), 113606 (arXiv:2212.10706).
16. T. Xia, G. Zuo, M. Xia, and J. Seberry, *Constructions of new families for supplementary difference sets*, Australasian Journal of Combinatorics **85**(2) (2023), 220-227.
17. C. Bodkin and I. M. Wanless, *Mutually orthogonal binary frequency squares of mixed type*, in *New Advances in Designs, Codes and Cryptography: Stinson66*, Fields Institute Communications **86** (2024), 1-23, doi:10.1007/978-3-031-48679-1_1 (arXiv:2212.01746; Theorem 6.2).
18. C. Bodkin, N. J. Cavenagh, and I. M. Wanless, *Maximal sets of mutually orthogonal frequency squares and Doehlert-Klee designs*, Designs, Codes and Cryptography **94**(10) (Sep 2026), arXiv:2511.00921.
19. A. Zulauf, *On the number of representations of an integer as a sum of primes belonging to given arithmetical progressions*, Compositio Mathematica **15** (1962-1964), 64-69.
20. Nyam-Osor, upper-bound preprint for binary MOFS reporting $(n - 2)^2 + 1$ (October 2026, preprint / public non-peer-reviewed disclosure), DOI `10.5281/zenodo.23615150`.
21. `12fn/open-math-progress`, `research/mofs-order-10/` (commit `4247efc7c6300254e3bf5777f3d30265803f23bd`, published 2026-12-20, public non-peer-reviewed disclosure: Lean 4 + Mathlib formalization proving 39 binary MOFS at order 10 and orders $10 + 4b$).
22. W. Lyle, *Binary Mutually Orthogonal Frequency Squares of Order $2 \pmod 4$ up to $k = 169$ (`binary-mofs-order-2mod4-169`, v1.0.0)*, GitHub & Zenodo (published 2026-12-29 22:13 UTC, public non-peer-reviewed disclosure), DOI `10.5281/zenodo.25771098`, `https://github.com/waydelyle/binary-mofs-order-2mod4-169`.
23. `google-deepmind/formal-papers`, `PaperLib/Combinatorics/HadamardMatrix/` (prior Lean 4 formalizations of Paley, Hadamard, and supplementary difference set constructions).
