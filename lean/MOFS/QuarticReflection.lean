module

public import MOFS.Translation

@[expose] public section

/-! ## Norm multiplication and quartic decoding -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

structure Frame (F : Type*) [Field F] [DecidableEq F] [Fintype F] where
  c : F
  d : F
  hc : c ≠ 0
  hd : quadraticChar F d = -1
  disc : quadraticChar F (c^2 - 4*d) = -1
  mod4 : Fintype.card F % 4 = 1

def flipD : D F → D F
  | none => none
  | some t => some (-t)

omit [DecidableEq F] [Fintype F] in
@[simp] theorem flip_flip (z : D F) : flipD (flipD z) = z := by cases z <;> simp [flipD]



namespace Frame
variable (p : Frame F)
def N (z : V F) := z.1^2 + p.c*z.1*z.2 + p.d*z.2^2
def M (z w : V F) : V F :=
  (z.1*w.1-p.d*z.2*w.2, z.2*w.1+(z.1+p.c*z.2)*w.2)
def m (z t : D F) := dir (p.M (rep z) (rep t))
def k (z t : D F) := coord (p.M (rep z) (rep t))
def j (z : D F) := decide (χ (p.N (rep z)) = -1)
/-- This choice fixes the orientation at infinity. -/
def i0 := p.d ^ ((Fintype.card F - 1) / 4)
def phase (b : Bool) : F := if b then p.i0 else 1
def W (z : V F) := p.N z ^ ((Fintype.card F - 1) / 4)
def u (z : D F) : ℤ := if p.W (rep z) = p.phase (p.j z) then 1 else -1

include p in
theorem odd : ringChar F ≠ 2 := by
  rw [Ne,FiniteField.even_card_iff_char_two]
  have := p.mod4; omega

include p in
theorem minus : χ (-1) = 1 := by
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)) with h|h
  · exact h
  have e := quadraticChar_eq_pow_of_char_ne_two' p.odd (-1)
  rw [h,show Fintype.card F / 2 = 2 * ((Fintype.card F - 1) / 4) by
    have := p.mod4; omega,pow_mul] at e
  norm_num at e
  exact False.elim (Ring.two_ne_zero p.odd (by linear_combination -e))

theorem N_ne (z : D F) : p.N (rep z) ≠ 0 := by
  have hd : p.d ≠ 0 := by
    intro h
    have e := p.hd; rw [h,quadraticChar_zero] at e; contradiction
  cases z with
  | none => simpa [N,rep] using hd
  | some t =>
    intro h
    simp [N,rep] at h
    have ht : t ≠ 0 := by intro e; simp [e] at h
    apply quadraticChar_neg_one_iff_not_isSquare.mp p.disc
    refine ⟨(2+p.c*t)/t, ?_⟩
    field_simp
    linear_combination -4*h

theorem N_mul (z t : V F) : p.N (p.M z t) = p.N z * p.N t := by
  unfold N M; dsimp; ring

theorem act (z t : D F) : p.k z t • rep (p.m z t) = p.M (rep z) (rep t) := polar _

theorem k_ne (z t : D F) : p.k z t ≠ 0 := by
  apply coord_ne
  intro h
  have he := p.N_mul (rep z) (rep t)
  rw [h] at he
  exact mul_ne_zero (p.N_ne z) (p.N_ne t) (by simpa [N] using he.symm)

theorem act_det (z t w : D F) :
    p.k z t * p.k z w * L (p.m z w) (rep (p.m z t)) =
      p.N (rep z) * L w (rep t) := by
  calc
    _ = det (p.k z t • rep (p.m z t)) (p.k z w • rep (p.m z w)) := by
      simp [L,det]; ring
    _ = _ := by rw [p.act,p.act]; simp [L,det,M,N]; ring

theorem perm (z : D F) : Function.Bijective (p.m z) := by
  apply Finite.injective_iff_bijective.mp
  intro t w h
  have e := p.act_det z t w
  rw [(parallel _ _).mpr h.symm,mul_zero] at e
  exact ((parallel _ _).mp ((mul_eq_zero.mp e.symm).resolve_left (p.N_ne z))).symm

theorem color (z : D F) : χ (p.N (rep z)) = eps (p.j z) := by
  rcases quadraticChar_dichotomy (p.N_ne z) with h|h <;> unfold j <;> rw [h] <;> decide

theorem norm_act (z t : D F) :
    p.k z t ^ 2 * p.N (rep (p.m z t)) = p.N (rep z) * p.N (rep t) := by
  rw [← p.N_mul,← p.act]; simp [N]; ring

theorem rotate (z t : D F) : p.j (p.m z t) = (p.j z ^^ p.j t) := by
  have e := congrArg (χ) (p.norm_act z t)
  rw [map_mul,quadraticChar_sq_one' (p.k_ne z t),one_mul,map_mul,p.color,p.color,p.color] at e
  revert e
  cases p.j (p.m z t) <;> cases p.j z <;> cases p.j t <;> decide

@[simp] theorem origin : p.j (some 0) = false := by
  unfold j
  rw [show p.N (rep (some 0)) = 1 by simp [N,rep],map_one]; decide

@[simp] theorem infinity : p.j none = true := by
  unfold j
  rw [show p.N (rep none) = p.d by simp [N,rep],p.hd]; decide

theorem i0_sq : p.i0^2 = -1 := by
  unfold i0
  rw [← pow_mul,show (Fintype.card F - 1) / 4 * 2 = Fintype.card F / 2 by
    have := p.mod4; omega,← quadraticChar_eq_pow_of_char_ne_two' p.odd,p.hd]; norm_num

theorem unit (z : D F) : p.u z ^ 2 = 1 := by unfold u; split <;> decide

theorem decode (z : D F) : p.W (rep z) = (p.u z : F) * p.phase (p.j z) := by
  have h : p.W (rep z) ^ 2 = p.phase (p.j z) ^ 2 := by
    unfold W
    rw [← pow_mul,show (Fintype.card F - 1) / 4 * 2 = Fintype.card F / 2 by
      have := p.mod4; omega,← quadraticChar_eq_pow_of_char_ne_two' p.odd,p.color]
    cases p.j z <;> simp [eps,phase,p.i0_sq]
  unfold u
  split
  · simp_all only [Int.cast_one,one_mul]
  · simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (by assumption)

theorem phase_ne (b : Bool) : p.phase b ≠ 0 := by
  cases b
  · exact one_ne_zero
  · intro h
    change p.i0 = 0 at h
    have := p.i0_sq; simp [h] at this

include p in
theorem sign_inj {a b : ℤ} (ha : a^2 = 1) (hb : b^2 = 1) (h : (a:F) = b) : a = b := by
  have h2 := Ring.two_ne_zero p.odd
  rcases signed ha with rfl|rfl <;> rcases signed hb with rfl|rfl <;> norm_num at h ⊢
  · exact h2 (by linear_combination h)
  · exact h2 (by linear_combination -h)

theorem rotate_u (z t : D F) :
    χ (p.k z t) * p.u (p.m z t) = p.u z * p.u t * eps (p.j z && p.j t) := by
  apply p.sign_inj
  · rw [mul_pow,quadraticChar_sq_one (p.k_ne z t),p.unit,one_mul]
  · simp only [mul_pow,p.unit,eps_sq,one_mul]
  apply mul_right_cancel₀ (p.phase_ne (p.j (p.m z t)))
  have e := congrArg (fun a => a ^ ((Fintype.card F - 1)/4)) (p.norm_act z t)
  rw [mul_pow,mul_pow (p.N (rep z)),← pow_mul,show 2 * ((Fintype.card F - 1)/4) = Fintype.card F/2 by
    have := p.mod4; omega,← quadraticChar_eq_pow_of_char_ne_two' p.odd] at e
  change (χ (p.k z t) : F) * p.W (rep (p.m z t)) = p.W (rep z) * p.W (rep t) at e
  rw [p.decode,p.decode,p.decode] at e
  push_cast
  rw [mul_assoc,e,p.rotate]
  have hp (i j : Bool) : p.phase i * p.phase j = (eps (i && j) : F) * p.phase (i ^^ j) := by
    cases i <;> cases j <;> simp [phase,eps,← sq,p.i0_sq]
  rw [mul_mul_mul_comm (p.u z : F),hp]; ring

@[simp] theorem u_zero : p.u (some 0) = 1 := by simp [u,phase,W,N,rep]
@[simp] theorem u_inf : p.u none = 1 := by simp [u,phase,W,N,rep,i0]

end Frame
end
end MOFS

/-! ## The transform and a reflected pair of distinct colors -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

namespace Frame
variable (p : Frame F)

theorem equal_colors : #{z | p.j z = false} = #{z | p.j z = true} := by
  apply card_bij' (fun z _ => p.m none z) (fun z _ => (Equiv.ofBijective _ (p.perm none)).symm z)
  · simp [p.rotate]
  · intro z hz
    let e := Equiv.ofBijective _ (p.perm none)
    have h : p.m none (e.symm z) = z := e.apply_symm_apply _
    have ht := congrArg p.j h
    simp [p.rotate, (mem_filter.mp hz).2] at ht
    exact mem_filter.mpr ⟨mem_univ _,ht⟩
  · exact fun z _ => (Equiv.ofBijective _ (p.perm none)).symm_apply_apply z
  · exact fun z _ => (Equiv.ofBijective _ (p.perm none)).apply_symm_apply z

open Polynomial in
theorem switched : ∃ z, p.j z = false ∧ p.j (flipD z) = true := by
  by_contra! h
  have inv (z : D F) : p.j z = p.j (flipD z) := by
    have h₁ := h z
    have h₂ := h (flipD z)
    rw [flip_flip] at h₂
    cases e : p.j z <;> cases e' : p.j (flipD z) <;> simp_all
  let n := Fintype.card F / 2
  let f (a : F) := (1 + Polynomial.C a * X + Polynomial.C p.d * X^2 : F[X])
  have deg (a : F) : (f a ^ n).natDegree < #(@univ F _) := by
    rw [natDegree_pow,card_univ]
    have hd : (f a).natDegree ≤ 2 := by
      apply (natDegree_add_le ..).trans
      apply max_le
      · apply (natDegree_add_le ..).trans
        apply max_le
        · simp
        · exact natDegree_mul_le.trans (by simp)
      · exact natDegree_mul_le.trans (by simp)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left n hd) (by unfold n; have := p.mod4; omega)
  have eq : f p.c ^ n = f (-p.c) ^ n := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ univ _ (max_lt (deg _) (deg _))
    intro t _
    have he : (χ (p.N (rep (some t))) : F) = (χ (p.N (rep (some (-t))) ) : F) := by
      rw [p.color,p.color,inv (some t)]; rfl
    rw [quadraticChar_eq_pow_of_char_ne_two' p.odd,quadraticChar_eq_pow_of_char_ne_two' p.odd] at he
    simpa [f,N,rep,n] using he
  have hder := congrArg (fun g : F[X] => eval 0 (derivative g)) eq
  simp [derivative_pow,f] at hder
  have he : (2:F) * n + 1 = 0 := by
    rw [← FiniteField.cast_card_eq_zero F]
    have ht : 2*n+1 = Fintype.card F := by unfold n; have := p.mod4; omega
    simpa using congrArg (Nat.cast : ℕ → F) ht
  apply p.hc
  linear_combination p.c * he - hder

def component (i : Bool) (z : D F) := if p.j z = i then p.u z else 0
def A := trf (p.component false) (some 0)
def J := trf (p.component true) (some 0)

theorem rotate_C (z t : D F) :
    C z (p.m z t) * p.u (p.m z t) = C (some 0) t * (eps (p.j z) *
      (p.u z * p.u t * eps (p.j z && p.j t))) := by
  have he : p.k z t * L z (rep (p.m z t)) = p.N (rep z) * L (some 0) (rep t) := by
    unfold L
    rw [← det_smul,p.act]
    simp [M,N,rep,det]; ring
  have h := congrArg (χ) he
  rw [map_mul,map_mul,p.color] at h
  unfold C
  rw [← p.rotate_u,mul_left_comm,← mul_assoc,← h]
  linear_combination -(χ (L z (rep (p.m z t))) * p.u (p.m z t)) * quadraticChar_sq_one (p.k_ne z t)

theorem transform (i : Bool) (z : D F) :
    trf (p.component i) z = p.u z * (if p.j z = i then eps i * p.A else p.J) := by
  unfold A J trf
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (p.perm z))]
  split <;> rename_i h <;> simp only [mul_sum] <;> apply sum_congr rfl <;> intro t _ <;>
    simp only [Equiv.ofBijective_apply,component,p.rotate,mul_ite,mul_zero,p.rotate_C] <;>
    revert h <;> cases p.j z <;> cases p.j t <;> cases i <;> simp [eps] <;> ring

/-- The transform has constant squared norm, even when A vanishes. -/
theorem norm : p.A^2 + p.J^2 = q := by
  have hh : ∑ z, C z (some 0) * trf (p.component false) z = q := by
    simp only [trf,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,gram p.odd]
    simp only [δ,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    simp [component]
  have he : ∑ z, C z (some 0) * trf (p.component false) z =
      p.A * trf (p.component false) (some 0) + p.J * trf (p.component true) (some 0) := by
    conv_lhs => simp only [p.transform false]
    conv_rhs => unfold trf
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [Ct z,p.minus]
    cases e : p.j z <;> simp [component,e,eps] <;> ring
  rw [he] at hh
  exact (show p.A^2 + p.J^2 = p.A*p.A + p.J*p.J by ring).trans hh

include p in
theorem flip_trf (x : D F → ℤ) (z : D F) :
    trf (fun t => x (flipD t)) z = trf x (flipD z) := by
  apply Fintype.sum_equiv (show D F ≃ D F from ⟨flipD,flipD,flip_flip,flip_flip⟩)
  intro t
  suffices C z t = C (flipD z) (flipD t) by rw [this]; rfl
  cases z <;> cases t <;> simp [-quadraticChar_apply,C,L,det,rep,flipD]
  rw [show ∀ a b : F, -a + b = -1*(a-b) by intro _ _; ring,map_mul,p.minus,one_mul]

end Frame
end
end MOFS

/-! ## Prescribed sign sums in eight classes -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

theorem pair_count {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (T : α → α) (inv : ∀ x, T (T x) = x) (cl : ∀ x ∈ s, T x ∈ s) :
    #s % 2 = #{x ∈ s | T x = x} % 2 := by
  let e := Fintype.equivFin α
  have h : #{x ∈ s | e x < e (T x)} = #{x ∈ s | e (T x) < e x} := by
    apply card_bij' (fun x _ => T x) (fun x _ => T x)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨cl x a, by simpa only [inv] using b⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨cl x a, by simpa only [inv] using b⟩
    · exact fun x _ => inv x
    · exact fun x _ => inv x
  have ht : #{x ∈ s | e x < e (T x)} + #{x ∈ s | e (T x) < e x} +
      #{x ∈ s | T x = x} = #s := by
    simp only [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ s, 1 := by
        apply sum_congr rfl
        intro x _
        simp only [← e.injective.eq_iff (a := T x) (b := x)]
        split_ifs <;> omega
      _ = _ := by simp
  omega

theorem allocate {α : Type*} [DecidableEq α] (s : Finset α) (v : ℤ)
    (lo : -(#s:ℤ) ≤ v) (hi : v ≤ #s) (par : v % 2 = (#s:ℤ) % 2) :
    ∃ e : α → ℤ, (∀ x, e x ^ 2 = 1) ∧ ∑ x ∈ s, e x = v := by
  obtain ⟨t,ht,he⟩ := le_card_iff_exists_subset_card.mp
    (show ((v+#s)/2).toNat ≤ #s by omega)
  refine ⟨fun x => 2 * (if x ∈ t then 1 else 0) - 1,fun x => ?_,?_⟩
  · dsimp only; split <;> decide
  · rw [sum_sub_distrib,← mul_sum,sum_boole,show s.filter (· ∈ t) = t by
      ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => ht h]
    rw [sum_const,nsmul_eq_mul,mul_one,he]; omega

abbrev GroupKey := Bool × Bool × Bool

def quota (odd : Bool) (g : GroupKey) : ℤ :=
  if g.1 = g.2.1 then
    if g.2.2 then (if g.1 && !odd then -1 else 1) else 0
  else if odd then eps g.2.2
  else if g.1 && !g.2.2 then 2 else 0

set_option maxHeartbeats 1500000 in
theorem allocation (p : Frame F) (b : D F → Bool)
    (hb : ∀ z, b (flipD z) = b z) (hf : ∀ z, flipD z = z → b z = true)
    (ht : ∃ z, p.j z = false ∧ p.j (flipD z) = true ∧ b z = false) :
    ∃ e : D F → ℤ, (∀ z, e z ^ 2 = 1) ∧
      (∀ i, ∑ z, (if p.j z = i then 0 else e z) = 1) ∧
      (∀ i, ∑ z, (if p.j (flipD z) = i then 0 else eps (b z) * e z) = 1) := by
  let g : D F → GroupKey := fun z => (p.j z, p.j (flipD z), b z)
  let S (k : GroupKey) := univ.filter (fun z => g z = k)
  let n (i j l : Bool) := #(S (i,j,l))
  have symm (i j l) : n i j l = n j i l := by
    unfold n
    refine card_bij' (fun z _ => flipD z) (fun z _ => flipD z) ?_ ?_
      (fun z _ => flip_flip z) (fun z _ => flip_flip z)
    all_goals
      intro z hz
      simp only [S,g,mem_filter,mem_univ,true_and,Prod.mk.injEq,flip_flip,hb] at hz ⊢
      tauto
  have diag (i l) : n i i l % 2 = if l then 1 else 0 := by
    have h := pair_count (S (i,i,l)) flipD flip_flip (by simp [S,g,hb]; tauto)
    have hx : {z ∈ S (i,i,l) | flipD z = z} =
        (if l then {if i then none else some (0:F)} else ∅) := by
      ext z
      have hn := hf none rfl
      have hz := hf (some 0) (by simp [flipD])
      cases z with
      | none => cases i <;> cases l <;> simp [S,g,hn,flipD]
      | some t =>
        by_cases he : t = 0
        · subst t; cases i <;> cases l <;> simp [S,g,hz,flipD]
        have hne : -t ≠ t := by
          intro eq
          apply mul_ne_zero (Ring.two_ne_zero p.odd) he
          linear_combination -eq
        cases i <;> cases l <;> simp [S,g,flipD,hne,he]
    unfold n
    rw [h,hx]; cases l <;> simp
  have total : n false false false + n false false true + n false true false +
      n false true true = #{z | p.j z = false} := by
    have hh := sum_fiberwise univ g (fun z => if p.j z = false then (1:ℕ) else 0)
    have e (k : GroupKey) : ∑ z ∈ S k, (if p.j z = false then (1:ℕ) else 0) =
        if k.1 = false then #(S k) else 0 := by
      calc
        _ = ∑ _z ∈ S k, (if k.1 = false then (1:ℕ) else 0) := by
          apply sum_congr rfl
          intro z hz
          rw [show p.j z = k.1 from congrArg Prod.fst (mem_filter.mp hz).2]
        _ = _ := by split <;> simp
    change ∑ k, ∑ z ∈ S k, _ = _ at hh
    simp only [e,Fintype.sum_prod_type,Fintype.sum_bool,sum_boole,Nat.cast_id] at hh
    unfold n
    simpa [add_comm,add_left_comm,add_assoc] using hh
  have size := card_filter_add_card_filter_not (s := univ) (fun z => p.j z = false)
  simp only [Bool.not_eq_false,card_univ,Fintype.card_option] at size
  have hc := p.equal_colors
  have hm := p.mod4
  have pos : 0 < n false true false := by
    obtain ⟨z,hz,hz',hz''⟩ := ht
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,Prod.ext hz (Prod.ext hz' hz'')⟩⟩
  let o := decide (n false true false % 2 = 1)
  have off : n false true false % 2 = n false true true % 2 := by
    have := diag false false
    have h := diag false true
    simp only [ite_true,Bool.false_eq_true,ite_false] at this h
    omega
  -- In the odd branch both off-diagonal groups have at least one member.
  -- In the even branch the selected positive group has at least two.
  have ex (k : GroupKey) : ∃ e : D F → ℤ, (∀ z, e z ^ 2 = 1) ∧
      ∑ z ∈ S k, e z = quota o k := by
    rcases k with ⟨i,j,l⟩
    have hd := diag i l
    have h₁ := symm true false false
    have h₂ := symm true false true
    apply allocate -- cases on the quota and the off-diagonal parity
    all_goals
      cases i <;> cases j <;> cases l <;> simp [quota,o,eps,← card_pos] at hd ⊢ <;>
        unfold n at * <;> try split_ifs
    all_goals omega
  choose E hu he using ex
  refine ⟨fun z => E (g z) z, fun z => hu _ _, ?_, ?_⟩
  all_goals
    intro i
    have weighted (w : GroupKey → ℤ) :
        ∑ z, w (g z) * E (g z) z = ∑ k, w k * quota o k := by
      rw [← sum_fiberwise univ g]
      apply sum_congr rfl
      intro k _
      rw [← he k,mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]
  · have hw := weighted (fun k => if k.1 = i then 0 else 1)
    cases i <;> cases ho : o <;>
      simpa [ho,g,Fintype.sum_prod_type,Fintype.sum_bool,quota,eps] using hw
  · have hw := weighted (fun k => if k.2.1 = i then 0 else eps k.2.2)
    cases i <;> cases ho : o <;>
      simpa [ho,g,Fintype.sum_prod_type,Fintype.sum_bool,quota,eps] using hw

end
end MOFS

/-! ## Assembly of the four blocks -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

namespace Frame
variable (p : Frame F)

def signedColor (α : ℤ) (z : D F) := (if p.j z then α else 1) * p.u z
def vec (α : ℤ) (i : Bool) (z : D F) :=
  if p.j z = i then p.signedColor α z else 0

theorem vec_trf (α : ℤ) (ha : α^2 = 1) (i : Bool) (z : D F) :
    trf (p.vec α i) z =
      p.signedColor α z * (if p.j z = i then eps i * p.A else α * p.J) := by
  have eq (t : D F) : p.vec α i t = (if i then α else 1) * p.component i t := by
    unfold vec signedColor component
    split <;> simp_all only [mul_zero]
  have h : trf (p.vec α i) z = (if i then α else 1) * trf (p.component i) z := by
    unfold trf
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [eq]; ring
  rw [h,p.transform]
  unfold signedColor
  rcases signed ha with rfl|rfl <;> cases p.j z <;> cases i <;> simp [eps]

include p in
set_option maxHeartbeats 2000000 in
theorem construct : ExistsBinaryMOFS (2 * Fintype.card F) (Fintype.card F ^ 2) := by
  obtain ⟨t,ht,ht'⟩ := p.switched
  let α := -(p.u t * p.u (flipD t))
  have ha : α^2 = 1 := by simp only [α,neg_sq,mul_pow,p.unit,one_mul]
  let s := p.signedColor α
  have hs (z) : s z ^ 2 = 1 := by
    simp only [s,signedColor,mul_pow,p.unit,mul_one]
    split <;> simp [ha]
  have hst : s (flipD t) = -s t := by
    simp only [s,signedColor,ht,ht',ite_true,Bool.false_eq_true,ite_false,one_mul,α]
    linear_combination -p.u t * p.unit (flipD t)
  let b := fun z => decide (s z = s (flipD z))
  have hbt : b t = false := by
    simp only [b,hst,decide_eq_false_iff_not]
    rcases signed (hs t) with h|h <;> rw [h] <;> decide
  have hb (z) : eps (b z) * s (flipD z) = -s z := by
    unfold b
    rcases signed (hs z) with h|h <;> rcases signed (hs (flipD z)) with e|e <;>
      rw [h,e] <;> decide
  obtain ⟨e,he,hr,hc⟩ := allocation p b (by simp [b,eq_comm]) (by
    intro z hz; simp [b,hz]) ⟨t,ht,ht',hbt⟩
  let a := fun (h : B) (z : D F) =>
    if h.1 = h.2 then (if p.j z = h.1 then 0 else e z)
    else (if p.j (flipD z) = h.1 then 0 else eps (b z) * e z)
  let x := fun (h : B) (z : D F) =>
    if h.1 = h.2 then p.vec α h.1 z else p.vec α h.1 (flipD z)
  let r : Bool → D F := fun i => if i then none else some 0
  let c : Bool → D F := fun i => if i then flipD t else t
  have tr (i j : Bool) (z : D F) : trf (x (i,j)) z =
      if i = j then s z * (if p.j z = i then eps i * p.A else α * p.J)
      else s (flipD z) * (if p.j (flipD z) = i then eps i * p.A else α * p.J) := by
    by_cases h : i = j
    · simp only [x,h,ite_true,s,p.vec_trf α ha]
    · simp only [x,ite_eq_right h,p.flip_trf,s,p.vec_trf α ha]
  have hu (i : Bool) (z : D F) : p.vec α i z ^ 2 = if p.j z = i then 1 else 0 := by
    change (if p.j z = i then s z else 0)^2 = _
    split <;> simp only [hs,zero_pow (by decide : 2 ≠ 0)]
  have fix (i : Bool) : flipD (r i) = r i := by cases i <;> simp [r,flipD]
  have jr (i : Bool) : p.j (r i) = i := by cases i <;> simp [r]
  have jc (i : Bool) : p.j (c i) = i := by cases i <;> simp [c,ht,ht']
  have fc (i : Bool) : flipD (c i) = c (!i) := by cases i <;> simp [c]
  apply translation (a := a) (x := x) (r := r) (c := c) _ p.odd
  constructor
  · intro i j h
    have h' := congrArg flipD h
    rw [fix,fc,h] at h'
    have he' := congrArg p.j h'
    rw [jc,jc] at he'
    cases j <;> contradiction
  · rintro ⟨i,j⟩ z
    dsimp only [a,x]
    by_cases h : i = j <;> simp only [h,ite_true,ite_false,hu] <;>
      split <;> simp only [mul_pow,eps_sq,he,one_mul,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero]
  · rintro ⟨i,j⟩
    by_cases h : i = j
    · simpa only [a,h,ite_true] using hr i
    · simpa only [a,ite_eq_right h] using hc i
  · intro z
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,tr]
    have co (i j : Bool) : x (i,j) z ^ 2 =
        if i = j then (if p.j z = i then 1 else 0) else
          (if p.j (flipD z) = i then 1 else 0) := by
      unfold x; dsimp only; split <;> apply hu
    simp only [co]
    cases p.j z <;> cases p.j (flipD z) <;>
      simp [mul_pow,hs,ha,eps] <;> linear_combination 2*p.norm
  · intro z
    left
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,tr,a]
    cases p.j z <;> cases p.j (flipD z) <;> simp <;>
      linear_combination (e z * α * p.J) * hb z
  · intro i
    simp only [a,tr,fix,jr]
    cases i <;> simp
  · intro i
    cases i <;> simp [a,tr,c,ht,ht',hst,eps]

end Frame

theorem exists_mofs_field_mod4_eq1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    ExistsBinaryMOFS (2 * Fintype.card F) (Fintype.card F ^ 2) := by
  have ho : ringChar F ≠ 2 := by rw [Ne,FiniteField.even_card_iff_char_two]; omega
  obtain ⟨d,hd⟩ := quadraticChar_exists_neg_one ho
  obtain ⟨c,hc,hdisc⟩ := exists_nonsquare_disc ho hd
  exact Frame.construct (F := F) ⟨c,d,hc,hd,hdisc,hq⟩

theorem exists_mofs_prime_power_mod4_eq1 (p r : ℕ) (hp : Nat.Prime p) (hr : 1 ≤ r)
    (hq : p ^ r % 4 = 1) : ExistsBinaryMOFS (2 * p ^ r) ((p ^ r) ^ 2) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p r)
  have he : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p r (by omega)]
  rw [← he] at hq ⊢
  exact exists_mofs_field_mod4_eq1 hq

end
end MOFS
