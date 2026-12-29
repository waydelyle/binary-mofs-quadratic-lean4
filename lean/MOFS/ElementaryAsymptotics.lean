module

public import MOFS.HadamardBorder
public import MOFS.QuarticReflection

@[expose] public section

/-! ## Binary clearing and the three-prime reduction -/

namespace MOFS

theorem odd_sq {r : ℕ} (hr : Odd r) : r^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  rw [Nat.odd_iff] at hr
  have he : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  rcases he with h|h|h|h <;> rw [h]

theorem five_mod (a : ℕ) : 5^a % 4 = 1 := by rw [Nat.pow_mod]; simp

theorem five_odd (a : ℕ) : Odd (5^a) := by rw [Nat.odd_iff]; have := five_mod a; omega

theorem small_seed (k : ℕ) (hk : 1 ≤ k) :
    ∃ m, Odd m ∧ m^2 ≤ 25*k ∧ ExistsBinaryMOFS (2*m) k := by
  have ex : ∃ a : ℕ, k ≤ (5^(a+1))^2 := by
    refine ⟨k,?_⟩
    have h := Nat.lt_pow_self (n := k) (show 1 < 5 by decide)
    rw [pow_succ 5 k]; nlinarith
  let a := Nat.find ex
  have ha : k ≤ (5^(a+1))^2 := Nat.find_spec ex
  refine ⟨5^(a+1),five_odd _,?_,restrict
    (exists_mofs_prime_power_mod4_eq1 5 (a+1) (by decide) (by omega) (five_mod _)) ha⟩
  have h : (5^a)^2 ≤ k := by
    by_cases he : a = 0
    · simpa [he] using hk
    have h := Nat.find_min ex (show a-1 < a by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact le_of_not_ge h
  rw [pow_succ 5 a,mul_pow]; omega

theorem small_coin (k i : ℕ) (hi : 8*2^i < k) :
    ∃ h, Pad k h ∧ h ≤ 5*k ∧ ∃ u, h = 8*2^i*(2*u+1) := by
  let H (a : ℕ) := 2^i * (4 * (5^(a+1)+1))
  have ex : ∃ a, k ≤ H a := by
    refine ⟨k,?_⟩
    have h := Nat.lt_pow_self (n := k) (show 1 < 5 by decide)
    have ht : 0 < 2^i := by positivity
    unfold H; rw [pow_succ]
    exact le_trans (show k ≤ 4*(5^k*5+1) by omega) (Nat.le_mul_of_pos_left _ ht)
  let a := Nat.find ex
  refine ⟨H a,Pad.single (Nat.find_spec ex) (scale_had
    (conference_four 5 (a+1) (by decide) (by omega) (five_odd _)) i),?_,?_⟩
  · by_cases he : a = 0
    · simp only [H,he]; omega
    have h := Nat.find_min ex (show a-1 < a by omega)
    change ¬ k ≤ H (a-1) at h
    unfold H at h ⊢
    rw [Nat.sub_add_cancel (by omega)] at h
    have hh := lt_of_not_ge h
    rw [pow_succ]
    calc
      _ ≤ 2^i * (4*(5^a+1)*5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [← mul_assoc]; omega
  · have h := five_mod (a+1)
    refine ⟨5^(a+1)/4,?_⟩
    unfold H
    rw [show 5^(a+1)+1 = 2*(2*(5^(a+1)/4)+1) by omega]; ring

theorem elementary_budget (r k d : ℕ) (hr : Odd r) (hk : 1 ≤ k)
    (width : k ≤ 8*2^d) (budget : (25+5*d)*k ≤ r^2) : ExistsBinaryMOFS (2*r) k := by
  have ex : ∃ i : ℕ, k ≤ 8*2^i := ⟨d,width⟩
  let a := Nat.find ex
  have ha : k ≤ 8*2^a := Nat.find_spec ex
  have had : a ≤ d := Nat.find_min' ex width
  obtain ⟨m,hm,hm',core⟩ := small_seed k hk
  have cost : m^2 + a*(5*k) ≤ r^2 := by nlinarith [Nat.mul_le_mul_right k had]
  apply mofs_border_extension core (by nlinarith)
  apply clear_bits (Pad k) (fun _ _ => Pad.add) (5*k) a 8
  · have := odd_sq hr; have := odd_sq hm; omega
  · omega
  · intro i hi
    exact small_coin k i (lt_of_not_ge (Nat.find_min ex hi))
  · intro t ht
    exact (Pad.single ha (by rw [mul_comm]; exact scale_had (had_pow 3) a)).multiple ht

theorem exists_mofs_near_quadratic_all_two_mod_four (r : ℕ) (hr : Odd r) :
    ExistsBinaryMOFS (2*r) (r^2 / (25 + 10 * Nat.log 2 r)) := by
  let k := r^2 / (25 + 10 * Nat.log 2 r)
  by_cases hk : k = 0
  · change ExistsBinaryMOFS _ k
    rw [hk]
    exact ⟨fun t => Fin.elim0 t,by simp [IsBinaryMOFS]⟩
  apply elementary_budget r k (2*Nat.log 2 r) hr (Nat.one_le_iff_ne_zero.mpr hk)
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    rw [pow_succ] at h
    rw [mul_comm 2 (Nat.log 2 r),pow_mul]
    have : k ≤ r^2 := Nat.div_le_self _ _
    nlinarith
  · rw [show 25+5*(2*Nat.log 2 r) = 25+10*Nat.log 2 r by omega,mul_comm]
    exact Nat.div_mul_le_self _ _

theorem half_large (r : ℕ) (hr : Odd r) (h : 41 ≤ r) : ExistsBinaryMOFS (2*r) r := by
  have ex : ∃ i : ℕ, r ≤ 8*2^i := ⟨r,by have := Nat.lt_two_pow_self (n := r); omega⟩
  let d := Nat.find ex
  apply elementary_budget r r d hr (by omega) (Nat.find_spec ex)
  have he : 25+5*d ≤ r := by
    by_cases hs : d ≤ 3
    · omega
    have bound (a : ℕ) : 25+5*(a+4) ≤ 8*2^(a+3) := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [show a+1+3 = (a+3)+1 by omega,pow_succ]; omega
    have hm := Nat.find_min ex (show d-1 < d by omega)
    have hb := bound (d-4)
    rw [show d-4+3 = d-1 by omega] at hb
    omega
  rw [sq]; exact Nat.mul_le_mul_right _ he

theorem mofs_three_primes_quadratic_padding (p a r p₁ p₂ p₃ : ℕ)
    (hp : p.Prime) (ha : 1 ≤ a) (hq : p^a % 4 = 1) (_hr : Odd r) (hle : p^a ≤ r)
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (o₁ : Odd p₁) (o₂ : Odd p₂) (o₃ : Odd p₃)
    (hs : 2*(p₁+1) + 2*(p₂+1) + 2*(p₃+1) = r^2 - (p^a)^2)
    (w₁ : (p^a)^2 ≤ 2*(p₁+1)) (w₂ : (p^a)^2 ≤ 2*(p₂+1))
    (w₃ : (p^a)^2 ≤ 2*(p₃+1)) : ExistsBinaryMOFS (2*r) ((p^a)^2) := by
  apply mofs_border_extension (exists_mofs_prime_power_mod4_eq1 p a hp ha hq) hle
  rw [← hs]
  exact .add (.add (.single w₁ (conference _ h₁ o₁)) (.single w₂ (conference _ h₂ o₂)))
    (.single w₃ (conference _ h₃ o₃))

end MOFS

/-! ## Small odd half-orders and the universal bound -/

namespace MOFS

theorem half_one : ExistsBinaryMOFS 2 1 := by
  refine ⟨fun _ i j => decide (i = j),?_⟩
  unfold IsBinaryMOFS
  decide +kernel

theorem half_three : ExistsBinaryMOFS 6 3 := by
  let rows : List ℕ := [49,26,44,14,21,35,50,28,41,35,14,21,52,25,42,21,35,14]
  refine ⟨fun t i j => (rows[6*t.val+i.val]?.getD 0).testBit j.val,?_⟩
  unfold IsBinaryMOFS rows
  decide +kernel

theorem had24 : Had 24 := conference_four 5 1 (by decide) (by decide) (five_odd 1)
theorem had104 : Had 104 := conference_four 5 2 (by decide) (by decide) (five_odd 2)

theorem half_small (r : ℕ) (hr : Odd r) (hs : r < 41) : ExistsBinaryMOFS (2*r) r := by
  have h5 : ExistsBinaryMOFS (2*5) 25 := exists_mofs_prime_power_mod4_eq1 5 1
    (by decide) (by decide) (by decide)
  have h25 : ExistsBinaryMOFS (2*25) 625 := exists_mofs_prime_power_mod4_eq1 5 2
    (by decide) (by decide) (by decide)
  rw [Nat.odd_iff] at hr
  have h : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 ∨ r = 17 ∨ r = 19 ∨ r = 21 ∨ r = 23 ∨ r = 25 ∨ r = 27 ∨ r = 29 ∨ r = 31 ∨ r = 33 ∨ r = 35 ∨ r = 37 ∨ r = 39 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact half_one
  · exact half_three
  · apply mofs_border_extension (restrict h5 (show 5 ≤ 25 by decide)) (by decide)
    exact (Pad.single (show 5 ≤ 2^3 by decide) (had_pow 3)).multiple (t := 0) (by decide)
  · apply mofs_border_extension (restrict h5 (show 7 ≤ 25 by decide)) (by decide)
    exact (Pad.single (show 7 ≤ 2^3 by decide) (had_pow 3)).multiple (t := 24) (by decide)
  · apply mofs_border_extension (restrict h5 (show 9 ≤ 25 by decide)) (by decide)
    exact Pad.add (Pad.single (show 9 ≤ 24 by decide) had24)
      ((Pad.single (show 9 ≤ 2^4 by decide) (had_pow 4)).multiple (t := 32) (by decide))
  · apply mofs_border_extension (restrict h5 (show 11 ≤ 25 by decide)) (by decide)
    exact (Pad.single (show 11 ≤ 2^4 by decide) (had_pow 4)).multiple (t := 96) (by decide)
  · apply mofs_border_extension (restrict h5 (show 13 ≤ 25 by decide)) (by decide)
    exact (Pad.single (show 13 ≤ 2^4 by decide) (had_pow 4)).multiple (t := 144) (by decide)
  · apply mofs_border_extension (restrict h5 (show 15 ≤ 25 by decide)) (by decide)
    exact Pad.add (Pad.single (show 15 ≤ 24 by decide) had24)
      ((Pad.single (show 15 ≤ 2^4 by decide) (had_pow 4)).multiple (t := 176) (by decide))
  · apply mofs_border_extension (restrict h5 (show 17 ≤ 25 by decide)) (by decide)
    exact Pad.add (Pad.single (show 17 ≤ 48 by decide) (sylvester had24))
      (Pad.add (Pad.single (show 17 ≤ 24 by decide) had24)
      ((Pad.single (show 17 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 192) (by decide)))
  · apply mofs_border_extension (restrict h5 (show 19 ≤ 25 by decide)) (by decide)
    exact Pad.add (Pad.single (show 19 ≤ 48 by decide) (sylvester had24))
      ((Pad.single (show 19 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 288) (by decide))
  · apply mofs_border_extension (restrict h5 (show 21 ≤ 25 by decide)) (by decide)
    exact (Pad.single (show 21 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 416) (by decide)
  · apply mofs_border_extension (restrict h5 (show 23 ≤ 25 by decide)) (by decide)
    exact Pad.add (Pad.single (show 23 ≤ 24 by decide) had24)
      ((Pad.single (show 23 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 480) (by decide))
  · apply mofs_border_extension (restrict h5 (show 25 ≤ 25 by decide)) (by decide)
    exact Pad.add (Pad.single (show 25 ≤ 48 by decide) (sylvester had24))
      (Pad.add (Pad.single (show 25 ≤ 104 by decide) had104)
      ((Pad.single (show 25 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 448) (by decide)))
  · apply mofs_border_extension (restrict h25 (show 27 ≤ 625 by decide)) (by decide)
    exact Pad.add (Pad.single (show 27 ≤ 104 by decide) had104)
      ((Pad.single (show 27 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 0) (by decide))
  · apply mofs_border_extension (restrict h25 (show 29 ≤ 625 by decide)) (by decide)
    exact Pad.add (Pad.single (show 29 ≤ 48 by decide) (sylvester had24))
      (Pad.add (Pad.single (show 29 ≤ 104 by decide) had104)
      ((Pad.single (show 29 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 64) (by decide)))
  · apply mofs_border_extension (restrict h25 (show 31 ≤ 625 by decide)) (by decide)
    exact Pad.add (Pad.single (show 31 ≤ 48 by decide) (sylvester had24))
      ((Pad.single (show 31 ≤ 2^5 by decide) (had_pow 5)).multiple (t := 288) (by decide))
  · apply mofs_border_extension (restrict h25 (show 33 ≤ 625 by decide)) (by decide)
    exact Pad.add (Pad.single (show 33 ≤ 96 by decide) (sylvester (sylvester had24)))
      (Pad.add (Pad.single (show 33 ≤ 48 by decide) (sylvester had24))
      ((Pad.single (show 33 ≤ 2^6 by decide) (had_pow 6)).multiple (t := 320) (by decide)))
  · apply mofs_border_extension (restrict h25 (show 35 ≤ 625 by decide)) (by decide)
    exact Pad.add (Pad.single (show 35 ≤ 48 by decide) (sylvester had24))
      (Pad.add (Pad.single (show 35 ≤ 104 by decide) had104)
      ((Pad.single (show 35 ≤ 2^6 by decide) (had_pow 6)).multiple (t := 448) (by decide)))
  · apply mofs_border_extension (restrict h25 (show 37 ≤ 625 by decide)) (by decide)
    exact Pad.add (Pad.single (show 37 ≤ 104 by decide) had104)
      ((Pad.single (show 37 ≤ 2^6 by decide) (had_pow 6)).multiple (t := 640) (by decide))
  · apply mofs_border_extension (restrict h25 (show 39 ≤ 625 by decide)) (by decide)
    exact (Pad.single (show 39 ≤ 2^6 by decide) (had_pow 6)).multiple (t := 896) (by decide)

theorem exists_mofs_half_n_all_two_mod_four (n : ℕ) (hmod : n % 4 = 2) (hn : 2 ≤ n) :
    ExistsBinaryMOFS n (n / 2) := by
  have _hpos : 1 ≤ n/2 := Nat.div_pos hn (by decide)
  have hr : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  suffices ExistsBinaryMOFS (2*(n/2)) (n/2) by rwa [show 2*(n/2) = n by omega] at this
  by_cases h : 41 ≤ n/2
  · exact half_large _ hr h
  · exact half_small _ hr (by omega)

end MOFS
