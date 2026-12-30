module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Binary Mutually Orthogonal Frequency Squares of Order 2 Modulo 4

A balanced binary frequency square of even order `n` is an `n x n` Boolean
matrix in which every row and every column contains exactly `n / 2` entries of
`true` and `n / 2` entries of `false`. A family of `k` such squares is mutually
orthogonal (MOFS) if for every pair of distinct indices `t != u` and every
Boolean pair `(b, d)`, the pair `(b, d)` occurs in exactly `(n / 2)^2` cells.

This Challenge states the flagship theorems proved unconditionally in `MOFS`:
1. **Infinite Quadratic Family (Quartic Reflection Theorem):** For every finite
   field `F` with `|F| % 4 = 1` (and every odd prime power `q = p^r = 1 mod 4`),
   `F(2q; q, q) >= q^2`.
2. **Elementary Zero-PNT and Universal `n / 2` Bounds:** For every odd `r >= 1`
   (every `n = 2r = 2 mod 4`),
   `F(2r; r, r) >= r^2 / (25 + 10 * Nat.log 2 r)` and `F(n; n/2, n/2) >= n / 2`.
3. **Deterministic 3-Prime Quadratic Padding Reduction:** The exact arithmetic
   reduction underlying `liminf_{n = 2 mod 4} F(n) / n^2 >= 1 / 16` (the Prime
   Number Theorem and Matomaki-Maynard-Shao 2017 remain outside Lean).
4. **Uniform Constant Floors and `q = 31` Seed:** `F(62; 31, 31) >= 961`,
   `F(n; n/2, n/2) >= 841` for all `n = 2 mod 4`, `n >= 82`, and
   `F(n; n/2, n/2) >= 961` for all `n = 2 mod 4`, `n >= 90`.
5. **Strict Inclusion Maximality:** Every regular `q^2`-translation family of
   balanced binary `MOFS(2q; q, q)` for odd `q = |F|` admits no additional
   orthogonal balanced binary frequency square.
-/

namespace MOFS
open Finset

/-- `S` is a family of `k` mutually orthogonal balanced binary frequency squares
of even order `n`: every row and column of each square has `n / 2` `true` and
`n / 2` `false` entries, and every distinct pair of squares achieves each of
the four Boolean pairs `(b, d)` exactly `(n / 2)^2` times. -/
def IsBinaryMOFS (n k : ℕ) (S : Fin k → Fin n → Fin n → Bool) : Prop :=
  n % 2 = 0 ∧
  (∀ t r, #{c | S t r c = true} = n / 2 ∧ #{c | S t r c = false} = n / 2) ∧
  (∀ t c, #{r | S t r c = true} = n / 2 ∧ #{r | S t r c = false} = n / 2) ∧
  ∀ t u, t ≠ u → ∀ b d : Bool,
    #{p : Fin n × Fin n | S t p.1 p.2 = b ∧ S u p.1 p.2 = d} = (n / 2)^2

/-- Existence of `k` mutually orthogonal balanced binary frequency squares of
order `n`. -/
def ExistsBinaryMOFS (n k : ℕ) : Prop := ∃ S, IsBinaryMOFS n k S

/-- Signed `{-1, +1}` encoding of a Boolean entry (`true -> 1`, `false -> -1`). -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- A `2q x 2q` integer square indexed by `Bool x F`. -/
abbrev Square.{u_2} (F : Type u_2) := (Bool × F) → (Bool × F) → ℤ

/-- Blockwise translation action on a `2q x 2q` square `X` over an additive
group `F`, allowing independent cell coordinate relabelings `e` per block. -/
def translate {F : Type*} [AddCommGroup F] (X : Square F)
    (e : Bool → Bool → Equiv.Perm (F × F))
    (u : F × F) (a b : Bool × F) : ℤ :=
  let z := (e a.1 b.1).symm (e a.1 b.1 (a.2,b.2) + u)
  X (a.1,z.1) (b.1,z.2)

/-! ## 1. Infinite Quadratic Family (Quartic Reflection) -/

/-- For every finite field `F` of cardinality `q = 1 (mod 4)`, there exist
`q^2` mutually orthogonal balanced binary frequency squares of order `2q`. -/
theorem exists_mofs_field_mod4_eq1.{u_2} {F : Type u_2} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    ExistsBinaryMOFS (2 * Fintype.card F) (Fintype.card F ^ 2) := by
  sorry

/-- For every odd prime power `q = p^r = 1 (mod 4)`, there exist `q^2`
mutually orthogonal balanced binary frequency squares of order `2q`. -/
theorem exists_mofs_prime_power_mod4_eq1 (p r : ℕ) (hp : Nat.Prime p) (hr : 1 ≤ r)
    (hq : p ^ r % 4 = 1) : ExistsBinaryMOFS (2 * p ^ r) ((p ^ r) ^ 2) := by
  sorry

/-! ## 2. Elementary Zero-PNT and Universal `n / 2` Bounds -/

/-- Unconditional elementary near-quadratic lower bound for every odd `r`:
`F(2r; r, r) >= floor(r^2 / (25 + 10 * floor(log_2 r)))`. -/
theorem exists_mofs_near_quadratic_all_two_mod_four (r : ℕ) (hr : Odd r) :
    ExistsBinaryMOFS (2*r) (r^2 / (25 + 10 * Nat.log 2 r)) := by
  sorry

/-- Universal linear lower bound for all singly even orders `n = 2 (mod 4)`,
`n >= 2`: `F(n; n/2, n/2) >= n / 2`. -/
theorem exists_mofs_half_n_all_two_mod_four (n : ℕ) (hmod : n % 4 = 2) (hn : 2 ≤ n) :
    ExistsBinaryMOFS n (n / 2) := by
  sorry

/-! ## 3. Deterministic 3-Prime Quadratic Padding Reduction -/

/-- Exact deterministic 3-prime checkerboard border-padding reduction: given a
prime-power seed `q = p^a = 1 (mod 4)` with `q <= r` and three odd primes
`p_1, p_2, p_3` whose doubled conference orders `2(p_i + 1) >= q^2` sum to
`r^2 - q^2`, there exist `q^2` binary MOFS of order `2r`. -/
theorem mofs_three_primes_quadratic_padding (p a r p₁ p₂ p₃ : ℕ)
    (hp : p.Prime) (ha : 1 ≤ a) (hq : p^a % 4 = 1) (_hr : Odd r) (hle : p^a ≤ r)
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (o₁ : Odd p₁) (o₂ : Odd p₂) (o₃ : Odd p₃)
    (hs : 2*(p₁+1) + 2*(p₂+1) + 2*(p₃+1) = r^2 - (p^a)^2)
    (w₁ : (p^a)^2 ≤ 2*(p₁+1)) (w₂ : (p^a)^2 ≤ 2*(p₂+1))
    (w₃ : (p^a)^2 ≤ 2*(p₃+1)) : ExistsBinaryMOFS (2*r) ((p^a)^2) := by
  sorry

/-! ## 4. Uniform Constant Floors and `q = 31` Seed -/

namespace Seed31

/-- Kernel-verified `ZMod 31` translation seed: `F(62; 31, 31) >= 961`. -/
theorem seed : ExistsBinaryMOFS 62 961 := by
  sorry

end Seed31

/-- Uniform constant floor `F(n; n/2, n/2) >= 841` for all `n = 2 (mod 4)`,
`n >= 82`. -/
theorem exists_mofs_floor_841 (n : ℕ) (hmod : n % 4 = 2) (hn : 82 ≤ n) :
    ExistsBinaryMOFS n 841 := by
  sorry

/-- Uniform constant floor `F(n; n/2, n/2) >= 961` for all `n = 2 (mod 4)`,
`n >= 90`. -/
theorem exists_mofs_floor_961 (n : ℕ) (hmod : n % 4 = 2) (hn : 90 ≤ n) :
    ExistsBinaryMOFS n 961 := by
  sorry

/-! ## 5. Strict Inclusion Maximality of `q^2`-Translation Families -/

/-- No regular `q^2`-translation family of balanced binary `MOFS(2q; q, q)`
over an odd finite additive group `F` can be extended by even one additional
orthogonal balanced binary frequency square. -/
theorem no_binary_extension {F : Type*} [Fintype F] [AddCommGroup F] {k n : ℕ}
    (ho : Odd (Fintype.card F))
    (X : Square F) (e : Bool → Bool → Equiv.Perm (F × F))
    (idx : F × F ≃ Fin k) (cell : Bool × F ≃ Fin n)
    (S : Fin (k+1) → Fin n → Fin n → Bool)
    (orbit : ∀ u a b, sg (S (idx u).castSucc (cell a) (cell b)) = translate X e u a b) :
    ¬ IsBinaryMOFS n (k+1) S := by
  sorry

end MOFS
