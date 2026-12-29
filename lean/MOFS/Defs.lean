module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! ## Balanced binary squares and signed moments -/

namespace MOFS
open Finset

def IsBinaryMOFS (n k : ℕ) (S : Fin k → Fin n → Fin n → Bool) : Prop :=
  n % 2 = 0 ∧
  (∀ t r, #{c | S t r c = true} = n / 2 ∧ #{c | S t r c = false} = n / 2) ∧
  (∀ t c, #{r | S t r c = true} = n / 2 ∧ #{r | S t r c = false} = n / 2) ∧
  ∀ t u, t ≠ u → ∀ b d : Bool,
    #{p : Fin n × Fin n | S t p.1 p.2 = b ∧ S u p.1 p.2 = d} = (n / 2)^2

def ExistsBinaryMOFS (n k : ℕ) : Prop := ∃ S, IsBinaryMOFS n k S

def eps (j : Bool) : ℤ := if j then -1 else 1
@[simp] theorem eps_sq (j : Bool) : eps j ^ 2 = 1 := by cases j <;> decide

def sg (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> decide

theorem signed {z : ℤ} (h : z^2 = 1) : z = 1 ∨ z = -1 :=
  sq_eq_one_iff.mp h

structure Signs {I R : Type*} [Fintype R] (s : I → R → R → ℤ) : Prop where
  unit : ∀ t r c, s t r c ^ 2 = 1
  row : ∀ t r, ∑ c, s t r c = 0
  col : ∀ t c, ∑ r, s t r c = 0
  orth : ∀ t u, t ≠ u → ∑ r, ∑ c, s t r c * s u r c = 0

variable {n k : ℕ}

private theorem countOne (hn : n % 2 = 0) (f : Fin n → Bool) (b : Bool) :
    ∑ i, sg (f i) = 0 ↔ #{i | f i = b} = n / 2 := by
  have h := sum_congr (s₁ := univ) (g := fun i => 2 * (if f i = b then (1:ℤ) else 0))
    (f := fun i => 1 + sg b * sg (f i)) rfl (by
      intro i _
      cases b <;> cases f i <;> decide)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  cases b <;> norm_num [sg] at h ⊢ <;> omega

private theorem countTwo (hn : n % 2 = 0) (f g : Fin n × Fin n → Bool)
    (hf : ∑ p, sg (f p) = 0) (hg : ∑ p, sg (g p) = 0) (b d : Bool) :
    ∑ p, sg (f p) * sg (g p) = 0 ↔ #{p | f p = b ∧ g p = d} = (n / 2)^2 := by
  have h := sum_congr (s₁ := univ)
    (g := fun p => 4 * (if f p = b ∧ g p = d then (1:ℤ) else 0))
    (f := fun p => 1 + sg b * sg (f p) + sg d * sg (g p) +
      (sg b * sg d) * (sg (f p) * sg (g p))) rfl (by
      intro p _
      cases b <;> cases d <;> cases f p <;> cases g p <;> decide)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, hf, hg, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h
  have he : (n:ℤ) = 2 * ↑(n/2) := by omega
  have he' : ((n*n:ℕ):ℤ) = 4 * ↑((n/2)^2 : ℕ) := by rw [Nat.cast_mul,Nat.cast_pow, he]; ring
  rw [he'] at h
  cases b <;> cases d <;> simp only [sg, ite_true, Bool.false_eq_true, ite_false, neg_mul, one_mul, mul_one, mul_neg, neg_neg] at h ⊢ <;> omega

theorem sign_iff (hn : n % 2 = 0) (S : Fin k → Fin n → Fin n → Bool) :
    IsBinaryMOFS n k S ↔ Signs (fun t r c => sg (S t r c)) := by
  have total (t : Fin k) (h : ∀ r, ∑ c, sg (S t r c) = 0) :
      ∑ p : Fin n × Fin n, sg (S t p.1 p.2) = 0 := by
    rw [Fintype.sum_prod_type]; simp [h]
  constructor
  · rintro ⟨_,hr,hc,hp⟩
    have row := fun t r => (countOne hn (S t r) true).mpr (hr t r).1
    refine ⟨fun _ _ _ => sg_sq _, row, fun t c =>
      (countOne hn (fun r => S t r c) true).mpr (hc t c).1, ?_⟩
    intro t u h
    simpa only [Fintype.sum_prod_type] using
      (countTwo hn _ _ (total t (row t)) (total u (row u)) true true).mpr (hp t u h _ _)
  · intro h
    refine ⟨hn, fun t r => ⟨(countOne hn _ _).mp (h.row t r), (countOne hn _ _).mp
      (h.row t r)⟩, fun t c => ⟨(countOne hn (fun r => S t r c) _).mp (h.col t c),
      (countOne hn (fun r => S t r c) _).mp (h.col t c)⟩, ?_⟩
    intro t u e b d
    apply (countTwo hn _ _ (total t (h.row t)) (total u (h.row u)) b d).mp
    rw [Fintype.sum_prod_type]; exact h.orth t u e

theorem of_signs {I R : Type*} [Fintype I] [Fintype R] {s : I → R → R → ℤ}
    (h : Signs s) (hn : n % 2 = 0) (hr : Fintype.card R = n) (hi : Fintype.card I = k) :
    ExistsBinaryMOFS n k := by
  let e := (Fintype.equivFinOfCardEq hr).symm
  let j := (Fintype.equivFinOfCardEq hi).symm
  refine ⟨fun t r c => decide (s (j t) (e r) (e c) = 1), (sign_iff hn _).mpr ?_⟩
  have eq (t r c) : sg (decide (s t r c = 1)) = s t r c := by
    rcases signed (h.unit t r c) with a|a <;> rw [a] <;> decide
  simp only [eq]
  refine ⟨fun _ _ _ => h.unit .., fun t r => (e.sum_comp _).trans (h.row (j t) (e r)),
    fun t c => (e.sum_comp (fun r => s (j t) r (e c))).trans (h.col (j t) (e c)), ?_⟩
  intro t u htu
  rw [← h.orth (j t) (j u) (j.injective.ne htu)]
  exact Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

theorem restrict {l : ℕ} (h : ExistsBinaryMOFS n k) (hl : l ≤ k) : ExistsBinaryMOFS n l := by
  obtain ⟨s,hn,hr,hc,hp⟩ := h
  exact ⟨fun t => s (Fin.castLE hl t), hn, fun _ => hr _, fun _ => hc _,
    fun _ _ he => hp _ _ (fun e => he (Fin.ext (congrArg (@Fin.val k) e)))⟩

end MOFS

/-! ## The discriminant and binary digit lemmas -/

namespace MOFS
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A collision between 1 and d makes x + d/x miss a nonzero value.
Patch the map at zero so the omitted value is automatically nonzero. -/
theorem exists_nonsquare_disc (hF : ringChar F ≠ 2) {d : F}
    (hd : quadraticChar F d = -1) :
    ∃ c : F, c ≠ 0 ∧ quadraticChar F (c^2 - 4*d) = -1 := by
  have hd0 : d ≠ 0 := by
    intro e
    rw [e, quadraticChar_zero] at hd
    contradiction
  have hd1 : d ≠ 1 := by
    intro e
    rw [e, map_one] at hd
    contradiction
  let f : F → F := fun x => if x = 0 then 0 else x + d/x
  have hns : ¬Function.Surjective f := by
    intro h
    apply hd1
    apply (Finite.injective_iff_surjective.mpr h)
    simp [f, hd0, add_comm]
  obtain ⟨c, hc⟩ := not_forall.mp hns
  refine ⟨c, ?_, quadraticChar_neg_one_iff_not_isSquare.mpr ?_⟩
  · intro e
    exact hc ⟨0, by simp [f, e]⟩
  · rintro ⟨y, hy⟩
    have ht : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    let x := (c + y) / 2
    have hr : (c - x) * x = d := by
      dsimp [x]
      field_simp
      linear_combination hy
    have hx : x ≠ 0 := by
      intro e
      apply hd0
      rw [← hr, e, mul_zero]
    exact hc ⟨x, by simp [f, hx, (eq_div_iff hx).mpr hr |>.symm]⟩

end MOFS

namespace MOFS
/-- Clear one binary digit at a time, spending at most L per digit.
P t denotes a decomposition at the requested width. -/
theorem clear_bits (P : ℕ → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (L : ℕ) (d : ℕ) (s T : ℕ) (dvd : s ∣ T) (budget : d*L ≤ T)
    (coins : ∀ i < d, ∃ h, P h ∧ h ≤ L ∧ ∃ u, h = s * 2^i * (2*u+1))
    (top : ∀ t, s * 2^d ∣ t → P t) : P T := by
  induction d generalizing s T with
  | zero => exact top T (by simpa using dvd)
  | succ d ih =>
    have tail : ∀ i < d, ∃ h, P h ∧ h ≤ L ∧ ∃ u, h = (s*2) * 2^i * (2*u+1) := by
      intro i hi
      obtain ⟨h,hP,hL,u,hu⟩ := coins (i+1) (by omega)
      exact ⟨h,hP,hL,u,by rw [hu, pow_succ]; ring⟩
    have last : ∀ t, s*2*2^d ∣ t → P t := by
      intro t ht
      apply top
      rwa [pow_succ, ← mul_assoc, mul_right_comm]
    rw [Nat.succ_mul] at budget
    obtain ⟨v,hv⟩ := dvd
    by_cases he : v % 2 = 0
    · exact ih (s*2) T ⟨v/2, by rw [hv, mul_assoc, show 2*(v/2) = v by omega]⟩
        (by omega) tail last
    obtain ⟨h,hP,hL,u,hu⟩ := coins 0 (by omega)
    simp only [pow_zero, mul_one] at hu
    have hd : s*2 ∣ T-h := by
      rw [hv, hu, ← Nat.mul_sub]
      refine ⟨v/2-u, ?_⟩
      rw [mul_assoc, show v-(2*u+1) = 2*(v/2-u) by omega]
    have ht := ih (s*2) (T-h) hd (by omega) tail last
    simpa [Nat.add_sub_of_le (show h ≤ T by omega)] using add h (T-h) hP ht

end MOFS

/-! ## Projective directions and the conference matrix -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

abbrev V (F : Type*) := F × F
abbrev D (F : Type*) := Option F
def rep : D F → V F
  | none => (0,1)
  | some t => (1,t)
def det (z w : V F) := z.1*w.2-z.2*w.1
def L (d : D F) (z : V F) := det z (rep d)
def coord (z : V F) := if z.1 = 0 then z.2 else z.1
def dir (z : V F) : D F := if z.1 = 0 then none else some (z.2/z.1)

omit [Fintype F] [DecidableEq F] in
theorem L_add (d : D F) (z w : V F) : L d (z+w) = L d z + L d w := by
  simp [L,det]; ring

omit [Fintype F] [DecidableEq F] in
theorem det_smul (a : F) (z w : V F) : det (a • z) w = a * det z w := by
  simp [det]; ring

omit [Fintype F] [DecidableEq F] in
theorem parallel (d e : D F) : L d (rep e) = 0 ↔ d = e := by
  cases d <;> cases e <;> simp [L,det,rep,sub_eq_zero]

omit [Fintype F] in
theorem polar (z : V F) : coord z • rep (dir z) = z := by
  by_cases h : z.1 = 0
  · ext <;> simp [dir,coord,h,rep]
  · ext <;> simp [dir,coord,h,rep] ; field_simp

omit [Fintype F] in
theorem polar_inv (d : D F) {a : F} (ha : a ≠ 0) :
    coord (a • rep d) = a ∧ dir (a • rep d) = d := by
  cases d <;> simp [coord,dir,rep,ha]

omit [Fintype F] in
theorem coord_ne {z : V F} (h : z ≠ 0) : coord z ≠ 0 := by
  intro e
  exact h (by simpa [e] using (polar z).symm)

omit [Fintype F] [DecidableEq F] in
theorem rep_ne (d : D F) : rep d ≠ 0 := by cases d <;> simp [rep,Prod.ext_iff]

omit [Fintype F] in
theorem on_line {z : V F} (hz : z ≠ 0) (d : D F) : L d z = 0 ↔ d = dir z := by
  have h : L d z = coord z * L d (rep (dir z)) := by
    unfold L; rw [← det_smul, polar]
  rw [h, mul_eq_zero, or_iff_right (coord_ne hz), parallel]

omit [DecidableEq F] in
theorem axes_bij {d e : D F} (h : d ≠ e) :
    Function.Bijective (fun z => (L d z, L e z)) := by
  apply Finite.injective_iff_bijective.mp
  rintro z w hw
  have h₁ := congrArg Prod.fst hw
  have h₂ := congrArg Prod.snd hw
  simp only [L, det] at h₁ h₂
  have hd := mt (parallel d e).mp h
  unfold L det at hd
  ext
  · apply mul_right_cancel₀ hd
    linear_combination (rep e).1 * h₁ - (rep d).1 * h₂
  · apply mul_right_cancel₀ hd
    linear_combination (rep e).2 * h₁ - (rep d).2 * h₂

def axes (d e : D F) (h : d ≠ e) : V F ≃ V F :=
  Equiv.ofBijective _ (axes_bij h)

def δ {α : Type*} [DecidableEq α] (a b : α) : ℤ := if a = b then 1 else 0

theorem lines (z : V F) : ∑ d : D F, δ (L d z) 0 =
    1 + (Fintype.card F : ℤ) * δ z 0 := by
  by_cases hz : z = 0
  · simp [hz,L,det,δ,D]; ring
  · simp [δ,on_line hz,hz]

def C (d e : D F) := quadraticChar F (L d (rep e))
def trf (x : D F → ℤ) (d : D F) := ∑ e, C d e * x e
def P (t : F) := (Fintype.card F : ℤ) * δ t 0 - 1

omit [DecidableEq F] in
theorem shiftSum {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (a : G) :
    ∑ t, f (t+a) = ∑ t, f t := Equiv.sum_comp (Equiv.addRight a) f

theorem corr (ho : ringChar F ≠ 2) (s : F) :
    ∑ t, quadraticChar F t * quadraticChar F (t+s) = P s := by
  by_cases hs : s = 0
  · have eq (t : F) : quadraticChar F t * quadraticChar F (t+s) = 1 - δ t 0 := by
      by_cases ht : t = 0
      · simp [ht,hs,δ]
      · rw [hs,add_zero,← sq,quadraticChar_sq_one ht]; simp [δ,ht]
    simp only [eq,sum_sub_distrib]; simp [δ,P,hs]
  have eq (t : F) : quadraticChar F t * quadraticChar F (t+s) = quadraticChar F (t⁻¹*s+1) - δ t 0 := by
    by_cases ht : t = 0
    · simp [ht,δ]
    rw [show t+s = t*(t⁻¹*s+1) by field_simp; ring, map_mul, ← mul_assoc,
      ← sq, quadraticChar_sq_one ht]
    simp [δ,ht]
  let e := (Equiv.inv F).trans ((Equiv.mulRight₀ s hs).trans (Equiv.addRight 1))
  have h : ∑ t, quadraticChar F (t⁻¹*s+1) = 0 := (e.sum_comp _).trans (quadraticChar_sum_zero ho)
  simp only [eq,sum_sub_distrib,h]
  simp [P,δ,hs]

theorem Ct (d e : D F) : C d e = quadraticChar F (-1) * C e d := by
  unfold C L
  rw [← map_mul, show det (rep e) (rep d) = -1 * det (rep d) (rep e) by unfold det; ring]

theorem gram (ho : ringChar F ≠ 2) (d e : D F) :
    ∑ r, C r d * C r e = (Fintype.card F : ℤ) * δ d e := by
  cases d <;> cases e
  · simp [-quadraticChar_apply,quadraticChar_zero,Fintype.sum_option,C,L,det,rep,δ,← sq]; exact quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))
  · rename_i y
    have h := (shiftSum (quadraticChar F) (-y)).trans (quadraticChar_sum_zero ho)
    simp [-quadraticChar_apply,quadraticChar_zero,Fintype.sum_option,C,L,det,rep,δ,← mul_sum,sub_eq_add_neg,h]
  · rename_i x
    have h := (shiftSum (quadraticChar F) (-x)).trans (quadraticChar_sum_zero ho)
    simp [-quadraticChar_apply,quadraticChar_zero,Fintype.sum_option,C,L,det,rep,δ,← sum_mul,sub_eq_add_neg,h]
  · rename_i x y
    have h := (shiftSum (fun t => quadraticChar F t * quadraticChar F (t+(x-y))) (-x)).trans (corr ho (x-y))
    simp only [show ∀ t : F, t - x + (x-y) = t-y by intro; ring, ← sub_eq_add_neg] at h
    simp [-quadraticChar_apply,Fintype.sum_option,C,L,det,rep,h,P,δ,sub_eq_zero]

theorem gramRows (ho : ringChar F ≠ 2) (d e : D F) :
    ∑ r, C d r * C e r = (Fintype.card F : ℤ) * δ d e := by
  rw [← gram ho]
  apply sum_congr rfl
  intro r _
  rw [Ct d r, Ct e r, mul_mul_mul_comm, ← sq,
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero),one_mul]

end
end MOFS
