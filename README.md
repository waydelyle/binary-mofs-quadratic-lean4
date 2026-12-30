# Binary MOFS of Order 2 Modulo 4: Infinite Quadratic Families, Uniform Lower Bounds, and Lean 4 Formalization

Formal Lean 4.36.0 + Mathlib proofs, full manuscript, and 15 independently verified witness suites establishing infinite quadratic families and uniform lower bounds for balanced binary mutually orthogonal frequency squares $F(n; n/2, n/2)$ at singly even orders $n \equiv 2 \pmod 4$.

## Main Results

Building on the classical $4\text{-}\{q^2; q(q-1)/2; q(q-2)\}$ supplementary difference set (4-SDS), quartic-character, and radial-Legendre framework of Xia and Liu (*JCTA* 1991; *JSPI* 1996), Leung, Ma, and Schmidt (2005), Xia, Xia, and Seberry (2005), and T. Xia, Zuo, M. Xia, and Seberry (*AJC* 2023), this work introduces (a) the SDS-to-MOFS $2 \times 2$ block translation reduction, (b) the 4-direction margin-matching condition, and (c) a search-free base-field quartic reflection construction over $\mathbb{F}_q$ proving:

1. **Infinite Quadratic Family (Theorem 3.1, formalized in Lean 4):** For every odd prime power $q \equiv 1 \pmod 4$,
   $$F(2q; q, q) \ge q^2.$$
2. **Unconditional Elementary Zero-PNT and Universal $n/2$ Bounds (Theorem 4.3, formalized in Lean 4):** For every positive odd integer $r$ (every $n = 2r \equiv 2 \pmod 4$, $n \ge 2$),
   $$F(2r; r, r) \ge \max\!\left(r,\; \left\lfloor \frac{r^2}{25 + 10 \lfloor \log_2 r \rfloor} \right\rfloor\right).$$
3. **Uniform Quadratic Asymptotic Lower Bound (Theorem 5.1):**
   $$\liminf_{\substack{n \to \infty \\ n \equiv 2 \pmod 4}} \frac{F(n; n/2, n/2)}{n^2} \ge \frac{1}{16}.$$
   *Formalization scope:* Lean 4 (`MOFS.mofs_three_primes_quadratic_padding`) formally proves the exact deterministic 3-prime padding reduction with zero custom axioms; the Prime Number Theorem and Matomaki-Maynard-Shao (*Proc. LMS* 2017) remain on paper.
4. **Uniform Constant Floors (Theorem 6.1, formalized in Lean 4):** Extending the Hadamard checkerboard border-padding framework of Britz, Cavenagh, Mammoliti, and Wanless (2020, Theorems 23 and 25, Corollary 24):
   - $F(n; n/2, n/2) \ge 841$ for all $n \equiv 2 \pmod 4$, $n \ge 82$ (theorem-only; manuscript Frobenius window $[1872, 2728]$, while Lean 4 `MOFS.pad_841` reuses the shared $[1936, 2896]$ window via `Pad.lower`);
   - $F(n; n/2, n/2) \ge 961$ for all $n \equiv 2 \pmod 4$, $n \ge 90$ (using the kernel-verified $q = 31$ seed).
5. **Strict Inclusion Maximality (Theorem 7.1, formalized in Lean 4):** Direct specialization, integer-Bessel alternative proof, and Lean 4 formalization of Britz et al. (2020, `arXiv:1912.08972`, Theorem 4) and Jedwab and Popatia (2020, *JCMCC* 116, Theorem 13; `arXiv:2003.03920`), confirming that every regular $q^2$-translation family of binary MOFS$(2q; q, q)$ is strictly inclusion-maximal.
6. **9 New Direct World-Record Witnesses ($q = 17..41$) in a 15-Order Verified Suite (`3,895,752` Total Pairs):**
   - Extends our earlier public disclosure [`waydelyle/binary-mofs-order-2mod4-169`](https://github.com/waydelyle/binary-mofs-order-2mod4-169) (`v1.0.0`, DOI `10.5281/zenodo.25771098`, published 2026-12-29 22:13 UTC), which first disclosed the $\mathbb{F}_q^2$ translation method and the $q \in \{5, 7, 9, 11, 13\}$ witnesses ($k = 25, 49, 81, 121, 169$).
   - Adds **9 genuinely new direct world records** for $q \in \{17, 19, 23, 25, 27, 29, 31, 37, 41\}$, led by **$F(82; 41, 41) \ge 1{,}681$** (`1,412,040` verified unordered pairs; $9.95\times$ the `v1.0.0` direct maximum and $42.0\times$ the prior peer-reviewed record $40$), while $q = 27$ ($n = 54, k = 729$) reaches **$42.9\times$** the prior peer-reviewed record $17$ for composite prime powers (prior peer-reviewed record: $\max(17, p-1)$ for odd primes $p$ and $17$ for composite prime powers via Britz et al., 2020, Theorem 25 and Rahim and Cavenagh, 2023).
   - Includes $q = 3$ ($n = 6, k = 9$) strictly as a small illustrative companion witness (not a record, since $F(6) = 17 > 9$ by Britz et al., 2020 and Bodkin and Wanless, 2024, Theorem 6.2).

## Lean 4 Formalization Scope

This repository provides the **first Lean 4 + Mathlib formalization of binary MOFS bounds** (explicitly crediting `google-deepmind/formal-papers` `PaperLib/Combinatorics/HadamardMatrix/` for prior Lean Paley, Hadamard, and SDS formalizations).

- Toolchain: `leanprover/lean4:v4.36.0` with pinned Mathlib (`lean/lake-manifest.json`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- All 320 audited declarations in `lean/Audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- All 6 modules pass both `lake --wfail build` (0 warnings) and `lake env leanchecker`.

## Repository Layout

- `paper/MANUSCRIPT.md` - Complete paper with proofs, literature positioning, and bibliography.
- `lean/` - Complete Lean 4.36.0 + Mathlib project (`MOFS/Defs.lean`, `Translation.lean`, `QuarticReflection.lean`, `HadamardBorder.lean`, `ElementaryAsymptotics.lean`, `Main.lean`, and `Audit.lean`).
- `witnesses/` - All 15 verified direct $k = q^2$ binary MOFS witness files (`q = 3..41`, `3,895,752` total pairs) and `MANIFEST.csv`.
- `verification/verify_mofs.cpp` - Standalone zero-dependency C++20 exact verifier.
- `verification/generate_all.py` - Standalone zero-dependency Python 3 deterministic generator for all 15 witnesses.
- `figures/` - Publication figures (`fig1_mofs_landscape.png`, `fig2_quartic_reflection_anatomy.png`) and reproducible generator `make_figures.py`.
- `SHA256SUMS` - SHA-256 digests covering every tracked repository file.
- `.zenodo.json` & `LICENSE` (MIT).

## Quickstart Verification

### 1. Verify All 15 Witnesses in C++20 (`3,895,752` Pairs)

```bash
clang++ -std=c++20 -O3 -Wall -Wextra -Werror verification/verify_mofs.cpp -o verify_mofs
./verify_mofs --suite witnesses
# Or verify a single witness, e.g., q = 41 (n = 82, k = 1681):
./verify_mofs witnesses/mofs_q41_n82_k1681.txt 82 1681
rm -f verify_mofs
```

### 2. Verify SHA-256 Checksums

```bash
shasum -a 256 -c SHA256SUMS
```

### 3. Build, Replay, and Axiom-Audit the Lean 4.36.0 Proofs

```bash
cd lean
lake exe cache get
lake --wfail build
for m in MOFS.Defs MOFS.Translation MOFS.QuarticReflection MOFS.HadamardBorder MOFS.ElementaryAsymptotics MOFS.Main; do
  lake env leanchecker "$m"
done
lake env lean Audit.lean
```

## Figures

![Binary MOFS Bounds Landscape](figures/fig1_mofs_landscape.png)

![Quartic Reflection Anatomy at q = 17](figures/fig2_quartic_reflection_anatomy.png)

## License

MIT License (Copyright 2026 Wayde Lyle). See [LICENSE](LICENSE).
