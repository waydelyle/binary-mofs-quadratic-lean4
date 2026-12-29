module

public import MOFS.Defs

@[expose] public section

/-! ## Hadamard constructions by column products -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

def IsHadamardMatrix (h : ℕ) (H : Fin h → Fin h → ℤ) : Prop :=
  (∀ i j, H i j = -1 ∨ H i j = 1) ∧
  ∀ i j, ∑ r, H r i * H r j = if i = j then (h : ℤ) else 0

def Had (h : ℕ) := ∃ H, IsHadamardMatrix h H

theorem mkHad {I : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (H : I → I → ℤ) (size : Fintype.card I = h)
    (unit : ∀ i j, H i j ^ 2 = 1)
    (gramH : ∀ i j, ∑ r, H r i * H r j = (h:ℤ) * δ i j) : Had h := by
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i j => H (e i) (e j),fun i j => (signed (unit _ _)).symm,?_⟩
  intro i j
  rw [Equiv.sum_comp e (fun r => H r (e i) * H r (e j)),gramH]
  simp [δ]

theorem had_one : Had 1 := ⟨fun _ _ => 1,by unfold IsHadamardMatrix; decide⟩

theorem sylvester {h : ℕ} (hh : Had h) : Had (2*h) := by
  obtain ⟨H,hu,hg⟩ := hh
  apply mkHad (fun r j : Bool × Fin h => eps (r.1 && j.1) * H r.2 j.2) (by simp)
  · intro i j
    rw [mul_pow,eps_sq,one_mul]
    exact sq_eq_one_iff.mpr (hu ..).symm
  · rintro ⟨b,i⟩ ⟨c,j⟩
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases b <;> cases c <;> simp [eps,δ,hg,sum_neg_distrib] <;> split_ifs <;> ring

theorem had_pow (d : ℕ) : Had (2^d) := by
  induction d with
  | zero => exact had_one
  | succ d ih => rw [pow_succ']; exact sylvester ih

theorem scale_had {h : ℕ} (hh : Had h) (d : ℕ) : Had (2^d*h) := by
  induction d with
  | zero => simpa using hh
  | succ d ih => rw [pow_succ',mul_assoc]; exact sylvester ih

theorem Csign (z t : D F) (x : ℤ) (hx : x^2 = 1) :
    (C z t + x * δ z t)^2 = 1 := by
  by_cases h : z = t
  · rw [C,(parallel _ _).mpr h,quadraticChar_zero]; simpa [δ,h] using hx
  · rw [δ,ite_eq_right h,mul_zero,add_zero]
    exact quadraticChar_sq_one (mt (parallel z t).mp h)

theorem dleft {I : Type*} [Fintype I] [DecidableEq I] (i : I) (f : I → ℤ) :
    ∑ r, δ r i * f r = f i := by simp [δ]
theorem dright {I : Type*} [Fintype I] [DecidableEq I] (i : I) (f : I → ℤ) :
    ∑ r, f r * δ r i = f i := by simp [δ]
theorem dsymm {I : Type*} [DecidableEq I] (i j : I) : δ i j = δ j i := by simp [δ,eq_comm]

theorem paley_field (hm : Fintype.card F % 4 = 3) : Had (Fintype.card F + 1) := by
  have ho : ringChar F ≠ 2 := by rw [Ne,FiniteField.even_card_iff_char_two]; omega
  have hneg : χ (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (by rw [FiniteField.isSquare_neg_one_iff]; exact not_not.mpr hm)
  apply mkHad (fun r d : D F => C r d + δ r d) (by simp)
  · intro r d; simpa only [one_mul] using Csign r d 1 (by decide)
  · intro i j
    simp only [add_mul,mul_add,sum_add_distrib,gram ho,dleft,dright]
    rw [Ct i j,hneg]
    push_cast; ring

def dbl (r d : Bool × D F) : ℤ :=
  if r.1 then
    if d.1 then -C d.2 r.2 - δ r.2 d.2 else C d.2 r.2 - δ r.2 d.2
  else if d.1 then C r.2 d.2 - δ r.2 d.2 else C r.2 d.2 + δ r.2 d.2

/-- Expand the four blocks of the column Gram matrix over the integers.
The mixed terms vanish by the row and column conference identities. -/
theorem conference_field (ho : ringChar F ≠ 2) : Had (2 * (Fintype.card F + 1)) := by
  apply mkHad (dbl (F := F)) (by simp)
  · rintro ⟨b,r⟩ ⟨c,d⟩
    cases b <;> cases c <;> simp only [dbl,ite_true,Bool.false_eq_true,ite_false]
    · simpa only [one_mul] using Csign r d 1 (by decide)
    · simpa only [neg_one_mul,sub_eq_add_neg] using Csign r d (-1) (by decide)
    · rw [dsymm r d]
      simpa only [neg_one_mul,sub_eq_add_neg] using Csign d r (-1) (by decide)
    · rw [dsymm r d,← neg_add',neg_sq]
      simpa only [one_mul] using Csign d r 1 (by decide)
  · rintro ⟨b,i⟩ ⟨c,j⟩
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases b <;> cases c <;>
      simp only [dbl,ite_true,ite_false,Bool.false_eq_true,sub_eq_add_neg,add_mul,mul_add,
        neg_mul,mul_neg,sum_add_distrib,sum_neg_distrib,gram ho,gramRows ho,
        dleft,dright] <;>
      simp [δ] <;> split_ifs <;> ring

theorem paley (p : ℕ) (hp : p.Prime) (hm : p % 4 = 3) : Had (p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [ZMod.card] using paley_field (F := ZMod p) (by rwa [ZMod.card])

theorem paley_power (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hm : p^r % 4 = 3) :
    Had (p^r+1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p r)
  have he : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p r (by omega)]
  rw [← he] at hm ⊢
  exact paley_field hm

theorem conference_power (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (ho : Odd (p^r)) :
    Had (2 * (p^r+1)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p r)
  have he : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p r (by omega)]
  rw [← he]
  apply conference_field
  rw [Ne,FiniteField.even_card_iff_char_two,he,Nat.odd_iff.mp ho]
  decide

theorem conference (p : ℕ) (hp : p.Prime) (ho : Odd p) : Had (2 * (p+1)) := by
  simpa using conference_power p 1 hp (by decide) (by simpa using ho)

theorem conference_four (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (ho : Odd (p^r)) :
    Had (4 * (p^r+1)) := by
  rw [show (4:ℕ) = 2*2 by decide,mul_assoc]; exact sylvester (conference_power p r hp hr ho)

end
end MOFS

/-! ## Additive closure and checkerboard borders -/

namespace MOFS
open Finset
noncomputable section

/-- The additive closure of the Hadamard orders at least k, including the empty sum. -/
inductive Pad (k : ℕ) : ℕ → Prop
  | zero : Pad k 0
  | single {h : ℕ} : k ≤ h → Had h → Pad k h
  | add {a b : ℕ} : Pad k a → Pad k b → Pad k (a+b)

variable {k m r h : ℕ}

theorem Pad.multiple (p : Pad k h) {t : ℕ} (ht : h ∣ t) : Pad k t := by
  obtain ⟨a,rfl⟩ := ht
  induction a with
  | zero => rw [mul_zero]; exact .zero
  | succ a ih => rw [Nat.mul_succ]; exact ih.add p

def Columns (I : Type*) [Fintype I] (k : ℕ) : Prop :=
  ∃ W : I → Fin k → ℤ, (∀ i j, W i j ^ 2 = 1) ∧
    ∀ j l, j ≠ l → ∑ i, W i j * W i l = 0

theorem Columns.reindex {I J : Type*} [Fintype I] [Fintype J] (hc : Columns I k)
    (h : Fintype.card J = Fintype.card I) : Columns J k := by
  obtain ⟨W,hu,hw⟩ := hc
  let e := Fintype.equivOfCardEq h
  refine ⟨fun i => W (e i),fun i j => hu _ _,fun j l he => ?_⟩
  exact (Equiv.sum_comp e (fun i => W i j * W i l)).trans (hw j l he)

theorem Pad.columns (p : Pad k h) : Columns (Fin h) k := by
  induction p with
  | zero => exact ⟨fun _ _ => 1,fun _ _ => by simp,by simp⟩
  | @single h le had =>
    obtain ⟨H,hu,hg⟩ := had
    refine ⟨fun i t => H i (Fin.castLE le t),fun i t => sq_eq_one_iff.mpr (hu _ _).symm,?_⟩
    intro j l he
    rw [hg,ite_eq_right (show Fin.castLE le j ≠ Fin.castLE le l from
      fun e => he (Fin.ext (congrArg (@Fin.val h) e)))]
  | @add a b _ _ ha hb =>
    obtain ⟨A,ua,ga⟩ := ha
    obtain ⟨B,ub,gb⟩ := hb
    apply Columns.reindex (I := Fin a ⊕ Fin b) _ (by simp)
    refine ⟨Sum.elim A B,?_,?_⟩
    · rintro (i|i) j
      · exact ua _ _
      · exact ub _ _
    · intro j l he
      rw [Fintype.sum_sum_type]
      exact (congrArg₂ (· + ·) (ga j l he) (gb j l he)).trans (add_zero _)

abbrev Half (m : ℕ) := Fin m × Bool
abbrev Border (m l : ℕ) :=
  (Fin m × Fin l) ⊕ (Fin l × Fin m) ⊕ (Fin l × Fin l)

def tile {m l : ℕ} (w : Fin m × Fin l → ℤ) (y : Half m) (z : Half l) :=
  w (y.1,z.1) * eps y.2 * eps z.2

theorem tile_row {l : ℕ} (w : Fin m × Fin l → ℤ) (y : Half m) :
    ∑ z, tile w y z = 0 := by
  rw [Fintype.sum_prod_type]; simp [tile,eps]

theorem tile_col {l : ℕ} (w : Fin m × Fin l → ℤ) (z : Half l) :
    ∑ y, tile w y z = 0 := by
  rw [Fintype.sum_prod_type]; simp [tile,eps]

theorem tile_dot {l : ℕ} (w v : Fin m × Fin l → ℤ) :
    ∑ y, ∑ z, tile w y z * tile v y z = 4 * ∑ i, w i * v i := by
  have h (y : Half m) (z : Half l) : tile w y z * tile v y z =
      w (y.1,z.1) * v (y.1,z.1) := by
    unfold tile
    rw [mul_mul_mul_comm,← sq,eps_sq,mul_one,mul_mul_mul_comm,← sq,eps_sq,mul_one]
  simp only [h,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  ring

theorem mofs_border_extension (core : ExistsBinaryMOFS (2*m) k) (le : m ≤ r)
    (pad : Pad k (r^2-m^2)) : ExistsBinaryMOFS (2*r) k := by
  obtain ⟨s,hs⟩ := core
  have H := (sign_iff (by omega) s).mp hs
  let l := r-m
  have he : r = m+l := by unfold l; omega
  have size : Fintype.card (Border m l) = Fintype.card (Fin (r^2-m^2)) := by
    simp only [Border,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have h : r^2 = m^2 + (m*l+(l*m+l*l)) := by rw [he]; ring
    omega
  obtain ⟨W,hw,hg⟩ := pad.columns.reindex size
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Half m) = 2*m by simp [mul_comm])
  let A := fun t i => W (Sum.inl i) t
  let Y := fun t i => W (Sum.inr (Sum.inl i)) t
  let Z := fun t i => W (Sum.inr (Sum.inr i)) t
  let U := fun t (y z : Half m) => sg (s t (e y) (e z))
  let f (t : Fin k) : Half m ⊕ Half l → Half m ⊕ Half l → ℤ :=
    Sum.elim (fun y => Sum.elim (U t y) (tile (A t) y))
      (fun y => Sum.elim (tile (Y t) y) (tile (Z t) y))
  apply of_signs (s := f) _ (by omega) (by simp [Half]; omega) (by simp)
  constructor
  · rintro t (y|y) (z|z) <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr,U,sg_sq,tile,mul_pow,eps_sq,A,Y,Z,hw,one_mul]
  · rintro t (y|y)
    · simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,tile_row,add_zero]
      exact (Equiv.sum_comp e (fun z => sg (s t (e y) z))).trans (H.row t (e y))
    · simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,tile_row,add_zero]
  · rintro t (z|z)
    · simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,tile_col,add_zero]
      exact (Equiv.sum_comp e (fun y => sg (s t y (e z)))).trans (H.col t (e z))
    · simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,tile_col,add_zero]
  · intro t u h
    have hu : ∑ y, ∑ z, U t y z * U u y z = 0 := by
      rw [← H.orth t u h]
      exact Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl
    have hw' := hg t u h
    simp only [Fintype.sum_sum_type] at hw'
    simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,
      tile_dot,hu,A,Y,Z]
    linear_combination 4*hw'

end
end MOFS
