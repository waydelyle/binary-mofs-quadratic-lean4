module

public import MOFS.Defs

@[expose] public section

/-! ## Integer line sums and the incidence identity -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

def seed (a x : D F → ℤ) (z : V F) : ℤ :=
  ∑ d, ∑ t : F, (a d + χ t * x d) * δ (t • rep d) z

def rad (g : V F → ℤ) (d : D F) (s : F) := ∑ z, g z * δ (L d z) s

theorem seed_unit (a x : D F → ℤ) (ha : ∑ d, a d = 1)
    (hx : ∀ d, a d ^ 2 + x d ^ 2 = 1) (z : V F) : seed a x z ^ 2 = 1 := by
  have ht (d : D F) (t : F) : (t • rep d : V F) = 0 ↔ t = 0 := by
    simp [smul_eq_zero,rep_ne]
  by_cases hz : z = 0
  · simp [seed,hz,δ,ht,ha]
  have he (d : D F) (t : F) : t • rep d = z ↔ d = dir z ∧ t = coord z := by
    constructor
    · intro e
      have hn : t ≠ 0 := by intro h; exact hz (e.symm.trans ((ht d t).mpr h))
      rw [← e]
      exact ⟨(polar_inv d hn).2.symm,(polar_inv d hn).1.symm⟩
    · rintro ⟨rfl,rfl⟩; exact polar _
  have eq (d : D F) (t : F) : δ (t • rep d) z = δ d (dir z) * δ t (coord z) := by
    by_cases h : d = dir z <;> simp [δ,he,h]
  simp only [seed,eq,← mul_assoc]
  simp [-quadraticChar_apply,δ,-sq_eq_one_iff]
  have hh := hx (dir z)
  have hz' : a (dir z) = 0 ∨ x (dir z) = 0 := by
    by_contra! h
    nlinarith [sq_pos_of_ne_zero h.1,sq_pos_of_ne_zero h.2]
  rcases hz' with h|h <;> rw [h] at hh ⊢ <;>
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, mul_zero, mul_pow,
      quadraticChar_sq_one (coord_ne hz), one_mul] using hh

theorem seed_sum (a x : D F → ℤ)
    (f : V F → ℤ) :
    ∑ z, seed a x z * f z = ∑ d, ∑ t : F, (a d + χ t * x d) * f (t • rep d) := by
  simp only [seed,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  simp [δ]

theorem total_seed (ho : ringChar F ≠ 2) (a x : D F → ℤ) (ha : ∑ d, a d = 1) :
    ∑ z, seed a x z = q := by
  have h := seed_sum a x (fun _ => 1)
  simpa only [mul_one,sum_add_distrib,← sum_mul,quadraticChar_sum_zero ho,zero_mul,
    add_zero,sum_const,card_univ,nsmul_eq_mul,← mul_sum,ha] using h

def profile (a b : ℤ) (s : F) := 1 + a * P s + b * χ s

theorem rad_seed (ho : ringChar F ≠ 2) (a x : D F → ℤ) (ha : ∑ d, a d = 1)
    (d : D F) (s : F) : rad (seed a x) d s = profile (a d) (trf x d) s := by
  unfold rad
  rw [seed_sum a x]
  have eq (e : D F) :
      ∑ t : F, (a e + χ t * x e) * δ (L d (t • rep e)) s =
        a e + (if d = e then a e * P s else 0) + C d e * x e * χ s := by
    simp only [L,det_smul]
    change ∑ t : F, (a e + χ t * x e) * δ (t * L d (rep e)) s = _
    by_cases he : d = e
    · have hz := (parallel d e).mpr he
      simp only [hz,mul_zero,← sum_mul,sum_add_distrib,quadraticChar_sum_zero ho,
        zero_mul,add_zero,sum_const,card_univ,nsmul_eq_mul,ite_eq_left he,C,quadraticChar_zero,P]
      rw [show δ (0:F) s = δ s 0 by simp [δ,eq_comm]]
      ring
    · have hn := mt (parallel d e).mp he
      have hc : χ (s / L d (rep e)) = χ s * χ (L d (rep e)) := by
        apply mul_right_cancel₀ (show χ (L d (rep e)) ≠ 0 from mt quadraticChar_eq_zero_iff.mp hn)
        rw [← map_mul,div_mul_cancel₀ _ hn,mul_assoc,← sq,quadraticChar_sq_one hn,mul_one]
      simp only [δ,← eq_div_iff hn,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
        ite_true,ite_eq_right he,hc,C]
      ring
  simp only [eq,sum_add_distrib,ha,sum_ite_eq,mem_univ,ite_true,← sum_mul,trf,profile]

theorem rad_pair (f g : V F → ℤ) :
    ∑ d, ∑ s, rad f d s * rad g d s =
      (∑ v, f v) * (∑ w, g w) + q * ∑ v, f v * g v := by
  have eq (d : D F) : ∑ s, rad f d s * rad g d s =
      ∑ v, ∑ w, f v * g w * δ (L d (v-w)) 0 := by
    unfold rad
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    have hs (w : V F) : L d (v-w) = 0 ↔ L d v = L d w := by
      rw [show L d (v-w) = L d v - L d w by simp [L,det]; ring,sub_eq_zero]
    simp only [mul_sum]
    rw [sum_comm]
    simp [δ,hs]
  simp only [eq]
  rw [sum_comm,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  simp only [← mul_sum,lines,mul_add,mul_one,sum_add_distrib]
  simp [δ,sub_eq_zero,mul_assoc,mul_comm]

end
end MOFS

/-! ## The translation certificate -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
local notation "q" => (Fintype.card F : ℤ)
local notation "χ" => quadraticChar F

abbrev B := Bool × Bool

theorem profile_corr (ho : ringChar F ≠ 2) (a b : ℤ) (s : F) :
    ∑ t, profile a b t * profile a b (t+s) =
      q + (q*a^2 + b^2)*P s + a*b*(q*(χ s + χ (-s))) := by
  have e (t : F) : profile a b t * profile a b (t+s) =
      (1-a)^2 + ((1-a)*b)*χ t + ((1-a)*b)*χ (t+s) + b^2*(χ t * χ (t+s)) +
      (a*q) * (δ t 0 * profile a b (t+s)) +
      (a*q) * (δ t (-s) * (1-a+b*χ t)) := by
    have he : δ (t+s) 0 = δ t (-s) := by simp [δ,add_eq_zero_iff_eq_neg]
    unfold profile P; rw [he]; ring
  have hz := (shiftSum (χ) s).trans (quadraticChar_sum_zero ho)
  simp only [e,sum_add_distrib,← mul_sum,hz,quadraticChar_sum_zero ho,corr ho,
    sum_const,card_univ,nsmul_eq_mul]
  simp only [δ,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,zero_add]
  unfold profile P; ring

theorem rad_shift (f : V F → ℤ) (u : V F) (d : D F) (s : F) :
    rad (fun z => f (z+u)) d s = rad f d (s+L d u) := by
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro z
  simp [L_add,δ]

structure Cert (a x : B → D F → ℤ) (r c : Bool → D F) : Prop where
  sep : ∀ i j, r i ≠ c j
  unit : ∀ h d, a h d ^ 2 + x h d ^ 2 = 1
  mass : ∀ h, ∑ d, a h d = 1
  energy : ∀ d, ∑ h, trf (x h) d ^ 2 = q * ∑ h, x h d ^ 2
  cross : ∀ d, (∑ h, a h d * trf (x h) d) = 0 ∨ χ (-1) = -1
  rows : ∀ i, a (i,true) (r i) = a (i,false) (r i) ∧
    trf (x (i,true)) (r i) = trf (x (i,false)) (r i)
  cols : ∀ j, a (true,j) (c j) = a (false,j) (c j) ∧
    trf (x (true,j)) (c j) = trf (x (false,j)) (c j)

variable {a x : B → D F → ℤ} {r c : Bool → D F}

theorem Cert.line_corr (H : Cert a x r c) (ho : ringChar F ≠ 2) (u v : V F) (d : D F) :
    ∑ h, ∑ s, rad (fun z => seed (a h) (x h) (z+u)) d s *
      rad (fun z => seed (a h) (x h) (z+v)) d s =
      4*q^2 * δ (L d (v-u)) 0 := by
  let w := L d (v-u)
  have e (h : B) : ∑ s, rad (fun z => seed (a h) (x h) (z+u)) d s *
      rad (fun z => seed (a h) (x h) (z+v)) d s =
      q + (q*a h d^2 + trf (x h) d^2)*P w +
        a h d * trf (x h) d * (q*(χ w + χ (-w))) := by
    rw [← profile_corr ho]
    apply Fintype.sum_equiv (Equiv.addRight (L d u))
    intro t
    have he : t + L d u + w = t + L d v := by simp [w,L,det]; ring
    simp only [rad_shift,rad_seed ho _ _ (H.mass h),Equiv.coe_addRight,he]
  have he : (∑ h, a h d^2) + ∑ h, x h d^2 = 4 := by
    rw [← sum_add_distrib]; simp [H.unit,B]
  have hc : (∑ h, a h d * trf (x h) d) * (q*(χ w + χ (-w))) = 0 := by
    rcases H.cross d with h|h
    · rw [h,zero_mul]
    · rw [← neg_one_mul w,map_mul,h]; ring
  simp only [e,sum_add_distrib,← sum_mul,← mul_sum,H.energy,hc,sum_const,
    card_univ,nsmul_eq_mul]
  rw [show (Fintype.card B : ℤ) = 4 by decide,← mul_add,he]
  unfold P w; ring

theorem Cert.orth (H : Cert a x r c) (ho : ringChar F ≠ 2) {u v : V F} (hu : u ≠ v) :
    ∑ h, ∑ z, seed (a h) (x h) (z+u) * seed (a h) (x h) (z+v) = 0 := by
  have hh := sum_congr (s₁ := univ) rfl (fun d _ => H.line_corr ho u v d)
  rw [sum_comm,← mul_sum,lines] at hh
  simp only [rad_pair,shiftSum,total_seed ho _ _ (H.mass _),sum_add_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,show (Fintype.card B : ℤ) = 4 by decide,
    δ,sub_eq_zero,ite_eq_right (Ne.symm hu)] at hh
  have hq : q ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  linear_combination hh

theorem axes_row {d e : D F} (h : d ≠ e) (f : V F → ℤ) (s : F) :
    ∑ t, f ((axes d e h).symm (s,t)) = rad f d s := by
  unfold rad
  rw [← Equiv.sum_comp (axes d e h).symm, Fintype.sum_prod_type]
  have he (z : V F) : L d ((axes d e h).symm z) = z.1 :=
    congrArg Prod.fst ((axes d e h).apply_symm_apply z)
  simp [he,δ]

theorem axes_col {d e : D F} (h : d ≠ e) (f : V F → ℤ) (s : F) :
    ∑ t, f ((axes d e h).symm (t,s)) = rad f e s := by
  unfold rad
  rw [← Equiv.sum_comp (axes d e h).symm, Fintype.sum_prod_type]
  have he (z : V F) : L e ((axes d e h).symm z) = z.2 :=
    congrArg Prod.snd ((axes d e h).apply_symm_apply z)
  simp [he,δ]

theorem translation (H : Cert a x r c) (ho : ringChar F ≠ 2) :
    ExistsBinaryMOFS (2 * Fintype.card F) (Fintype.card F ^ 2) := by
  let f := fun (u : V F) (h : B) z => seed (a h) (x h) (z+u)
  let s := fun (u : V F) (y z : Bool × F) => sg y.1 * sg z.1 *
    f u (y.1,z.1) ((axes _ _ (H.sep y.1 z.1)).symm (y.2,z.2))
  apply of_signs (s := s) _ (by omega) (by simp) (by simp [V,sq])
  constructor
  · intro u y z
    simp only [s,f,mul_pow,sg_sq,seed_unit _ _ (H.mass _) (H.unit _),one_mul]
  · rintro u ⟨i,t⟩
    simp only [s,Fintype.sum_prod_type,← mul_sum,Fintype.sum_bool]
    rw [axes_row (H.sep i true) (f u (i,true)) t, axes_row (H.sep i false) (f u (i,false)) t]
    simp only [f,rad_shift,rad_seed ho _ _ (H.mass _),(H.rows i).1,(H.rows i).2]
    simp [sg]
  · rintro u ⟨j,t⟩
    simp only [s,Fintype.sum_prod_type,← mul_sum,Fintype.sum_bool]
    rw [axes_col (H.sep true j) (f u (true,j)) t, axes_col (H.sep false j) (f u (false,j)) t]
    simp only [f,rad_shift,rad_seed ho _ _ (H.mass _),(H.cols j).1,(H.cols j).2]
    simp [sg]; split <;> ring
  · intro u v huv
    rw [← H.orth ho huv]
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← Fintype.sum_prod_type' (fun y z => s u (i,y) (j,z) * s v (i,y) (j,z)),
      ← Fintype.sum_prod_type' (fun y z => seed (a (i,j)) (x (i,j)) ((y,z)+u) *
        seed (a (i,j)) (x (i,j)) ((y,z)+v))]
    apply Fintype.sum_equiv (axes _ _ (H.sep i j)).symm
    intro z
    dsimp [s,f]
    rw [mul_mul_mul_comm,← sq,mul_pow,sg_sq,sg_sq,one_mul,one_mul]

end
end MOFS

/-! ## Strict inclusion maximality -/

namespace MOFS
open Finset
noncomputable section
variable {F : Type*} [Fintype F]

abbrev Square (F : Type*) := (Bool × F) → (Bool × F) → ℤ

structure Balanced (X : Square F) : Prop where
  unit : ∀ a b, X a b ^ 2 = 1
  row : ∀ a, ∑ b, X a b = 0
  col : ∀ b, ∑ a, X a b = 0

def block (X : Square F) (i j : Bool) : ℤ := ∑ x, ∑ y, X (i,x) (j,y)

theorem Balanced.checker {X : Square F} (hx : Balanced X) (i j : Bool) :
    block X i j = eps i * eps j * block X false false := by
  have row (a : Bool) : block X a true + block X a false = 0 := by
    unfold block
    rw [← sum_add_distrib]
    exact sum_eq_zero fun x _ => by
      simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using hx.row (a,x)
  have col (b : Bool) : block X true b + block X false b = 0 := by
    unfold block
    rw [sum_comm,show (∑ x, ∑ y, X (false,x) (b,y)) = ∑ y, ∑ x, X (false,x) (b,y)
      from sum_comm,← sum_add_distrib]
    exact sum_eq_zero fun y _ => by
      simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using hx.col (b,y)
  have := row false
  have ht := row true
  have hc := col false
  cases i <;> cases j <;> simp [eps] <;> omega

theorem Balanced.nonzero {X : Square F} (hx : Balanced X) (ho : Odd (Fintype.card F)) :
    block X false false ≠ 0 := by
  let f := fun z : F × F => X (false,z.1) (false,z.2)
  have eq (z : F × F) : f z = 2*(if f z = 1 then 1 else 0)-1 := by
    rcases signed (show f z ^ 2 = 1 from hx.unit _ _) with h|h <;> rw [h] <;> decide
  have e := sum_congr (s₁ := univ) rfl (fun z _ => eq z)
  rw [sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Fintype.sum_prod_type] at e
  have h := Nat.odd_iff.mp (ho.mul ho)
  change (∑ x, ∑ y, f (x,y)) ≠ 0
  rw [e]
  intro h0
  omega

/-- A regular action makes the orbit sum at each cell equal to its seed block total. -/
theorem regular_maximal {I : Type*} [Fintype I] (ho : Odd (Fintype.card F))
    (X : Square F) (hx : Balanced X) (S : I → Square F)
    (reg : ∀ i j x y, ∑ u, S u (i,x) (j,y) = block X i j)
    (T : Square F) (ht : Balanced T) :
    ¬ ∀ u, ∑ a, ∑ b, S u a b * T a b = 0 := by
  intro orth
  have h : ∑ u, ∑ a, ∑ b, S u a b * T a b = 0 := sum_eq_zero (fun u _ => orth u)
  rw [sum_comm] at h
  have inner (a : Bool × F) : ∑ u, ∑ b, S u a b * T a b =
      ∑ b : Bool × F, block X a.1 b.1 * T a b := by
    rw [sum_comm]
    apply sum_congr rfl
    rintro ⟨j,y⟩ _
    rw [← sum_mul,reg]
  have outer (i : Bool) : ∑ x, ∑ b : Bool × F, block X i b.1 * T (i,x) b =
      ∑ j, block X i j * block T i j := by
    simp only [Fintype.sum_prod_type,block,mul_sum]
    rw [sum_comm]
  simp only [inner] at h
  rw [Fintype.sum_prod_type] at h
  simp only [outer] at h
  simp only [Fintype.sum_bool] at h
  rw [hx.checker true true,hx.checker true false,hx.checker false true,
    ht.checker true true,ht.checker true false,ht.checker false true] at h
  norm_num [eps] at h
  exact h.elim (hx.nonzero ho) (ht.nonzero ho)

/-- In each block the cell coordinates may be relabelled independently. -/
def translate [AddCommGroup F] (X : Square F) (e : Bool → Bool → Equiv.Perm (F × F))
    (u : F × F) (a b : Bool × F) : ℤ :=
  let z := (e a.1 b.1).symm (e a.1 b.1 (a.2,b.2) + u)
  X (a.1,z.1) (b.1,z.2)

theorem mofs_translation_maximal [AddCommGroup F] (ho : Odd (Fintype.card F))
    (X : Square F) (hx : Balanced X) (e : Bool → Bool → Equiv.Perm (F × F))
    (T : Square F) (ht : Balanced T) :
    ¬ ∀ u, ∑ a, ∑ b, translate X e u a b * T a b = 0 := by
  apply regular_maximal ho X hx _ _ T ht
  intro i j x y
  let p := (Equiv.addLeft (e i j (x,y))).trans (e i j).symm
  have h := Equiv.sum_comp p (fun z => X (i,z.1) (j,z.2))
  rw [Fintype.sum_prod_type (fun z : F × F => X (i,z.1) (j,z.2))] at h
  exact h

/-- The first k squares comprise the orbit. No choice of the last square
can turn this into a Boolean MOFS. The equivalences force k = q^2 and n = 2q. -/
theorem no_binary_extension [AddCommGroup F] {k n : ℕ} (ho : Odd (Fintype.card F))
    (X : Square F) (e : Bool → Bool → Equiv.Perm (F × F))
    (idx : F × F ≃ Fin k) (cell : Bool × F ≃ Fin n)
    (S : Fin (k+1) → Fin n → Fin n → Bool)
    (orbit : ∀ u a b, sg (S (idx u).castSucc (cell a) (cell b)) = translate X e u a b) :
    ¬ IsBinaryMOFS n (k+1) S := by
  intro h
  have H := (sign_iff h.1 S).mp h
  let Y := fun t (a b : Bool × F) => sg (S t (cell a) (cell b))
  have bal (t : Fin (k+1)) : Balanced (Y t) := by
    refine ⟨fun _ _ => sg_sq _,?_,?_⟩
    · intro a
      exact (Equiv.sum_comp cell (fun j => sg (S t (cell a) j))).trans (H.row t (cell a))
    · intro b
      exact (Equiv.sum_comp cell (fun i => sg (S t i (cell b)))).trans (H.col t (cell b))
  have base : Y (idx 0).castSucc = X := by
    funext a b
    simp only [Y,orbit,translate,add_zero,Equiv.symm_apply_apply]
  have hx := bal (idx 0).castSucc
  rw [base] at hx
  apply mofs_translation_maximal ho X hx e _ (bal (Fin.last k))
  intro u
  have ne : (idx u).castSucc ≠ Fin.last k := by
    intro he
    have hval := congrArg Fin.val he
    simp at hval; omega
  rw [← H.orth _ _ ne]
  apply Fintype.sum_equiv cell
  intro a
  apply Fintype.sum_equiv cell
  intro b
  rw [orbit]

end
end MOFS
