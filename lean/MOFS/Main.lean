module

public import MOFS.ElementaryAsymptotics

@[expose] public section

/-!
# Binary mutually orthogonal frequency squares

The public statements use the Boolean counts in MOFS.Defs.
The field theorem and the independent finite seed both use MOFS.Translation.
The analytic reduction is conditional only on the displayed integer data.
-/

/-! ## Certificate on the 32 directions over ZMod 31 -/

namespace MOFS.Seed31
open Finset
noncomputable section
abbrev K := ZMod 31
instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

def r (i : Bool) : D K := some (if i then 3 else 8)
def c (i : Bool) : D K := some (if i then 6 else 2)
/-- Finite slopes occupy indices 0 through 30. Infinity has index 31. -/
def idx : D K → ℕ
  | none => 31
  | some t => t.val

def a (h : B) (d : D K) : ℤ :=
  let (i,j) := h
  let l : List ℤ :=
    if i then
      if j then
        [0, -1, 0, 1, -1, 1, 1, 0, 1, 1, 1, -1, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0]
      else
        [1, -1, 1, 1, -1, 0, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, -1, 0, 0, -1, 0, 1, 1, -1, 1, 0, 0, -1, 0, -1, -1, 0]
    else
      if j then
        [0, -1, 1, 0, -1, 1, 1, -1, 1, 1, 0, 1, 0, 0, 0, 0, -1, 1, -1, -1, 0, 1, 0, 0, 1, 0, -1, -1, -1, 0, 0, 1]
      else
        [1, 0, 1, 1, 0, 1, 1, -1, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, -1, 0, -1, -1, -1, -1, -1, -1, 0]
  l[idx d]?.getD 0

def x (h : B) (d : D K) : ℤ :=
  let (i,j) := h
  let l : List ℤ :=
    if i then
      if j then
        [1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 1, -1, 0, 1, 0, 1, -1, 1, 0, 1]
      else
        [0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, -1]
    else
      if j then
        [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, -1, 1, 0]
      else
        [0, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, -1, -1, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1]
  l[idx d]?.getD 0


set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem odd : ringChar K ≠ 2 := by
  rw [Ne,FiniteField.even_card_iff_char_two,ZMod.card]; decide

def ch (t : K) : ℤ := if t = 0 then 0 else if t^15 = 1 then 1 else -1

theorem ch_eq (t : K) : quadraticChar K t = ch t := by
  by_cases ht : t = 0
  · rw [ht,quadraticChar_zero]; decide
  have he := quadraticChar_eq_pow_of_char_ne_two' odd t
  rw [ZMod.card] at he
  change _ = t^15 at he
  unfold ch
  rw [ite_eq_right ht,← he]
  rcases quadraticChar_dichotomy ht with h|h <;> rw [h] <;> decide

def b (h : B) (d : D K) := ∑ e, ch (L d (rep e)) * x h e

theorem transform (h : B) (d : D K) : trf (x h) d = b h d := by
  simp only [trf,C,ch_eq,b]

theorem check_unit : ∀ h d, a h d ^ 2 + x h d ^ 2 = 1 := by decide +kernel
theorem check_mass : ∀ h, ∑ d, a h d = 1 := by decide +kernel
theorem check_energy : ∀ d, ∑ h, b h d ^ 2 = (31:ℤ) * ∑ h, x h d ^ 2 := by decide +kernel

theorem cert : Cert a x r c := by
  constructor
  · decide +kernel
  · exact check_unit
  · exact check_mass
  · simp only [transform,ZMod.card]; exact check_energy
  · intro d; right; rw [ch_eq]; decide +kernel
  · simp only [transform]; decide +kernel
  · simp only [transform]; decide +kernel

theorem seed : ExistsBinaryMOFS 62 961 := by
  have h := translation cert odd
  rw [ZMod.card] at h
  exact h

end
end MOFS.Seed31

/-! ## A complete window of 121 borders -/

namespace MOFS

/-- All the prime candidates in the table are below 44 squared. -/
theorem small_prime {n : ℕ} (h : 2 ≤ n ∧ n < 44^2 ∧
    ∀ i : Fin 44, 2 ≤ i.val → ¬i.val ∣ n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,fun m hm hl => h.2.2 ⟨m,?_⟩ hm⟩
  exact lt_of_le_of_lt hl (Nat.sqrt_lt.mpr (by simpa only [sq] using h.2.1))

def Window (s n : ℕ) := ∀ i < n, Pad 961 (s+8*i)

theorem Window.step {s n : ℕ} (a : Pad 961 s) (b : Window (s+8) n) : Window s (n+1) := by
  rintro (_|i) hi
  · simpa using a
  · rw [show s + 8*(i+1) = s+8+8*i by omega]
    exact b i (by omega)

theorem Window.empty (s : ℕ) : Window s 0 := by intro i hi; omega

private theorem h968 : Pad 961 968 := Pad.single (by decide) (paley 967 (small_prime (by decide +kernel)) (by decide))
private theorem h972 : Pad 961 972 := Pad.single (by decide) (paley 971 (small_prime (by decide +kernel)) (by decide))
private theorem h984 : Pad 961 984 := Pad.single (by decide) (paley 983 (small_prime (by decide +kernel)) (by decide))
private theorem h992 : Pad 961 992 := Pad.single (by decide) (paley 991 (small_prime (by decide +kernel)) (by decide))
private theorem h1020 : Pad 961 1020 := Pad.single (by decide) (paley 1019 (small_prime (by decide +kernel)) (by decide))
private theorem h1032 : Pad 961 1032 := Pad.single (by decide) (paley 1031 (small_prime (by decide +kernel)) (by decide))
private theorem h1040 : Pad 961 1040 := Pad.single (by decide) (paley 1039 (small_prime (by decide +kernel)) (by decide))
private theorem h1052 : Pad 961 1052 := Pad.single (by decide) (paley 1051 (small_prime (by decide +kernel)) (by decide))
private theorem h1064 : Pad 961 1064 := Pad.single (by decide) (paley 1063 (small_prime (by decide +kernel)) (by decide))
private theorem h1088 : Pad 961 1088 := Pad.single (by decide) (paley 1087 (small_prime (by decide +kernel)) (by decide))
private theorem h1092 : Pad 961 1092 := Pad.single (by decide) (paley 1091 (small_prime (by decide +kernel)) (by decide))
private theorem h1104 : Pad 961 1104 := Pad.single (by decide) (paley 1103 (small_prime (by decide +kernel)) (by decide))
private theorem h1124 : Pad 961 1124 := Pad.single (by decide) (paley 1123 (small_prime (by decide +kernel)) (by decide))
private theorem h1152 : Pad 961 1152 := Pad.single (by decide) (paley 1151 (small_prime (by decide +kernel)) (by decide))
private theorem h1164 : Pad 961 1164 := Pad.single (by decide) (paley 1163 (small_prime (by decide +kernel)) (by decide))
private theorem h1172 : Pad 961 1172 := Pad.single (by decide) (paley 1171 (small_prime (by decide +kernel)) (by decide))
private theorem h1188 : Pad 961 1188 := Pad.single (by decide) (paley 1187 (small_prime (by decide +kernel)) (by decide))
private theorem h1224 : Pad 961 1224 := Pad.single (by decide) (paley 1223 (small_prime (by decide +kernel)) (by decide))
private theorem h1232 : Pad 961 1232 := Pad.single (by decide) (paley 1231 (small_prime (by decide +kernel)) (by decide))
private theorem h1260 : Pad 961 1260 := Pad.single (by decide) (paley 1259 (small_prime (by decide +kernel)) (by decide))
private theorem h1280 : Pad 961 1280 := Pad.single (by decide) (paley 1279 (small_prime (by decide +kernel)) (by decide))
private theorem h1284 : Pad 961 1284 := Pad.single (by decide) (paley 1283 (small_prime (by decide +kernel)) (by decide))
private theorem h1292 : Pad 961 1292 := Pad.single (by decide) (paley 1291 (small_prime (by decide +kernel)) (by decide))
private theorem h1304 : Pad 961 1304 := Pad.single (by decide) (paley 1303 (small_prime (by decide +kernel)) (by decide))
private theorem h1308 : Pad 961 1308 := Pad.single (by decide) (paley 1307 (small_prime (by decide +kernel)) (by decide))
private theorem h1320 : Pad 961 1320 := Pad.single (by decide) (paley 1319 (small_prime (by decide +kernel)) (by decide))
private theorem h1328 : Pad 961 1328 := Pad.single (by decide) (paley 1327 (small_prime (by decide +kernel)) (by decide))
private theorem h1368 : Pad 961 1368 := Pad.single (by decide) (paley 1367 (small_prime (by decide +kernel)) (by decide))
private theorem h1400 : Pad 961 1400 := Pad.single (by decide) (paley 1399 (small_prime (by decide +kernel)) (by decide))
private theorem h1424 : Pad 961 1424 := Pad.single (by decide) (paley 1423 (small_prime (by decide +kernel)) (by decide))
private theorem h1428 : Pad 961 1428 := Pad.single (by decide) (paley 1427 (small_prime (by decide +kernel)) (by decide))
private theorem h1440 : Pad 961 1440 := Pad.single (by decide) (paley 1439 (small_prime (by decide +kernel)) (by decide))
private theorem h1448 : Pad 961 1448 := Pad.single (by decide) (paley 1447 (small_prime (by decide +kernel)) (by decide))
private theorem h1452 : Pad 961 1452 := Pad.single (by decide) (paley 1451 (small_prime (by decide +kernel)) (by decide))
private theorem h1460 : Pad 961 1460 := Pad.single (by decide) (paley 1459 (small_prime (by decide +kernel)) (by decide))
private theorem h1472 : Pad 961 1472 := Pad.single (by decide) (paley 1471 (small_prime (by decide +kernel)) (by decide))
private theorem h1488 : Pad 961 1488 := Pad.single (by decide) (paley 1487 (small_prime (by decide +kernel)) (by decide))
private theorem h1500 : Pad 961 1500 := Pad.single (by decide) (paley 1499 (small_prime (by decide +kernel)) (by decide))
private theorem h1512 : Pad 961 1512 := Pad.single (by decide) (paley 1511 (small_prime (by decide +kernel)) (by decide))
private theorem h1524 : Pad 961 1524 := Pad.single (by decide) (paley 1523 (small_prime (by decide +kernel)) (by decide))
private theorem h1532 : Pad 961 1532 := Pad.single (by decide) (paley 1531 (small_prime (by decide +kernel)) (by decide))
private theorem h1544 : Pad 961 1544 := Pad.single (by decide) (paley 1543 (small_prime (by decide +kernel)) (by decide))
private theorem h1560 : Pad 961 1560 := Pad.single (by decide) (paley 1559 (small_prime (by decide +kernel)) (by decide))
private theorem h1568 : Pad 961 1568 := Pad.single (by decide) (paley 1567 (small_prime (by decide +kernel)) (by decide))
private theorem h1572 : Pad 961 1572 := Pad.single (by decide) (paley 1571 (small_prime (by decide +kernel)) (by decide))
private theorem h1584 : Pad 961 1584 := Pad.single (by decide) (paley 1583 (small_prime (by decide +kernel)) (by decide))
private theorem h1608 : Pad 961 1608 := Pad.single (by decide) (paley 1607 (small_prime (by decide +kernel)) (by decide))
private theorem h1620 : Pad 961 1620 := Pad.single (by decide) (paley 1619 (small_prime (by decide +kernel)) (by decide))
private theorem h1628 : Pad 961 1628 := Pad.single (by decide) (paley 1627 (small_prime (by decide +kernel)) (by decide))
private theorem h1664 : Pad 961 1664 := Pad.single (by decide) (paley 1663 (small_prime (by decide +kernel)) (by decide))
private theorem h1668 : Pad 961 1668 := Pad.single (by decide) (paley 1667 (small_prime (by decide +kernel)) (by decide))
private theorem h1700 : Pad 961 1700 := Pad.single (by decide) (paley 1699 (small_prime (by decide +kernel)) (by decide))
private theorem h1724 : Pad 961 1724 := Pad.single (by decide) (paley 1723 (small_prime (by decide +kernel)) (by decide))
private theorem h1748 : Pad 961 1748 := Pad.single (by decide) (paley 1747 (small_prime (by decide +kernel)) (by decide))
private theorem h1760 : Pad 961 1760 := Pad.single (by decide) (paley 1759 (small_prime (by decide +kernel)) (by decide))
private theorem h1784 : Pad 961 1784 := Pad.single (by decide) (paley 1783 (small_prime (by decide +kernel)) (by decide))
private theorem h1788 : Pad 961 1788 := Pad.single (by decide) (paley 1787 (small_prime (by decide +kernel)) (by decide))
private theorem h1812 : Pad 961 1812 := Pad.single (by decide) (paley 1811 (small_prime (by decide +kernel)) (by decide))
private theorem h1824 : Pad 961 1824 := Pad.single (by decide) (paley 1823 (small_prime (by decide +kernel)) (by decide))
private theorem h1832 : Pad 961 1832 := Pad.single (by decide) (paley 1831 (small_prime (by decide +kernel)) (by decide))
private theorem h1848 : Pad 961 1848 := Pad.single (by decide) (paley 1847 (small_prime (by decide +kernel)) (by decide))
private theorem h1868 : Pad 961 1868 := Pad.single (by decide) (paley 1867 (small_prime (by decide +kernel)) (by decide))
private theorem h1872 : Pad 961 1872 := Pad.single (by decide) (paley 1871 (small_prime (by decide +kernel)) (by decide))
private theorem h1880 : Pad 961 1880 := Pad.single (by decide) (paley 1879 (small_prime (by decide +kernel)) (by decide))
private theorem h1908 : Pad 961 1908 := Pad.single (by decide) (paley 1907 (small_prime (by decide +kernel)) (by decide))
private theorem w2904 : Window 2904 0 := Window.empty 2904
private theorem w2896 : Window 2896 1 := Window.step (h1064.add h1832) w2904
private theorem w2888 : Window 2888 2 := Window.step (h1020.add h1868) w2896
private theorem w2880 : Window 2880 3 := Window.step (h972.add h1908) w2888
private theorem w2872 : Window 2872 4 := Window.step (h992.add h1880) w2880
private theorem w2864 : Window 2864 5 := Window.step (h984.add h1880) w2872
private theorem w2856 : Window 2856 6 := Window.step (h984.add h1872) w2864
private theorem w2848 : Window 2848 7 := Window.step (h968.add h1880) w2856
private theorem w2840 : Window 2840 8 := Window.step (h968.add h1872) w2848
private theorem w2832 : Window 2832 9 := Window.step (h984.add h1848) w2840
private theorem w2824 : Window 2824 10 := Window.step (h992.add h1832) w2832
private theorem w2816 : Window 2816 11 := Window.step (h968.add h1848) w2824
private theorem w2808 : Window 2808 12 := Window.step (h984.add h1824) w2816
private theorem w2800 : Window 2800 13 := Window.step (h968.add h1832) w2808
private theorem w2792 : Window 2792 14 := Window.step (h968.add h1824) w2800
private theorem w2784 : Window 2784 15 := Window.step (h972.add h1812) w2792
private theorem w2776 : Window 2776 16 := Window.step (h992.add h1784) w2784
private theorem w2768 : Window 2768 17 := Window.step (h984.add h1784) w2776
private theorem w2760 : Window 2760 18 := Window.step (h972.add h1788) w2768
private theorem w2752 : Window 2752 19 := Window.step (h968.add h1784) w2760
private theorem w2744 : Window 2744 20 := Window.step (h984.add h1760) w2752
private theorem w2736 : Window 2736 21 := Window.step (h1152.add h1584) w2744
private theorem w2728 : Window 2728 22 := Window.step (h968.add h1760) w2736
private theorem w2720 : Window 2720 23 := Window.step (h972.add h1748) w2728
private theorem w2712 : Window 2712 24 := Window.step (h1092.add h1620) w2720
private theorem w2704 : Window 2704 25 := Window.step (h1040.add h1664) w2712
private theorem w2696 : Window 2696 26 := Window.step (h972.add h1724) w2704
private theorem w2688 : Window 2688 27 := Window.step (h1020.add h1668) w2696
private theorem w2680 : Window 2680 28 := Window.step (h1052.add h1628) w2688
private theorem w2672 : Window 2672 29 := Window.step (h972.add h1700) w2680
private theorem w2664 : Window 2664 30 := Window.step (h1092.add h1572) w2672
private theorem w2656 : Window 2656 31 := Window.step (h992.add h1664) w2664
private theorem w2648 : Window 2648 32 := Window.step (h984.add h1664) w2656
private theorem w2640 : Window 2640 33 := Window.step (h972.add h1668) w2648
private theorem w2632 : Window 2632 34 := Window.step (h968.add h1664) w2640
private theorem w2624 : Window 2624 35 := Window.step (h1040.add h1584) w2632
private theorem w2616 : Window 2616 36 := Window.step (h1032.add h1584) w2624
private theorem w2608 : Window 2608 37 := Window.step (h1040.add h1568) w2616
private theorem w2600 : Window 2600 38 := Window.step (h972.add h1628) w2608
private theorem w2592 : Window 2592 39 := Window.step (h972.add h1620) w2600
private theorem w2584 : Window 2584 40 := Window.step (h1040.add h1544) w2592
private theorem w2576 : Window 2576 41 := Window.step (h968.add h1608) w2584
private theorem w2568 : Window 2568 42 := Window.step (h984.add h1584) w2576
private theorem w2560 : Window 2560 43 := Window.step (h992.add h1568) w2568
private theorem w2552 : Window 2552 44 := Window.step (h968.add h1584) w2560
private theorem w2544 : Window 2544 45 := Window.step (h972.add h1572) w2552
private theorem w2536 : Window 2536 46 := Window.step (h968.add h1568) w2544
private theorem w2528 : Window 2528 47 := Window.step (h968.add h1560) w2536
private theorem w2520 : Window 2520 48 := Window.step (h1020.add h1500) w2528
private theorem w2512 : Window 2512 49 := Window.step (h968.add h1544) w2520
private theorem w2504 : Window 2504 50 := Window.step (h972.add h1532) w2512
private theorem w2496 : Window 2496 51 := Window.step (h972.add h1524) w2504
private theorem w2488 : Window 2488 52 := Window.step (h1040.add h1448) w2496
private theorem w2480 : Window 2480 53 := Window.step (h968.add h1512) w2488
private theorem w2472 : Window 2472 54 := Window.step (h972.add h1500) w2480
private theorem w2464 : Window 2464 55 := Window.step (h992.add h1472) w2472
private theorem w2456 : Window 2456 56 := Window.step (h968.add h1488) w2464
private theorem w2448 : Window 2448 57 := Window.step (h1020.add h1428) w2456
private theorem w2440 : Window 2440 58 := Window.step (h968.add h1472) w2448
private theorem w2432 : Window 2432 59 := Window.step (h972.add h1460) w2440
private theorem w2424 : Window 2424 60 := Window.step (h972.add h1452) w2432
private theorem w2416 : Window 2416 61 := Window.step (h968.add h1448) w2424
private theorem w2408 : Window 2408 62 := Window.step (h968.add h1440) w2416
private theorem w2400 : Window 2400 63 := Window.step (h972.add h1428) w2408
private theorem w2392 : Window 2392 64 := Window.step (h968.add h1424) w2400
private theorem w2384 : Window 2384 65 := Window.step (h984.add h1400) w2392
private theorem w2376 : Window 2376 66 := Window.step (h1092.add h1284) w2384
private theorem w2368 : Window 2368 67 := Window.step (h968.add h1400) w2376
private theorem w2360 : Window 2360 68 := Window.step (h992.add h1368) w2368
private theorem w2352 : Window 2352 69 := Window.step (h984.add h1368) w2360
private theorem w2344 : Window 2344 70 := Window.step (h1040.add h1304) w2352
private theorem w2336 : Window 2336 71 := Window.step (h968.add h1368) w2344
private theorem w2328 : Window 2328 72 := Window.step (h1020.add h1308) w2336
private theorem w2320 : Window 2320 73 := Window.step (h992.add h1328) w2328
private theorem w2312 : Window 2312 74 := Window.step (h984.add h1328) w2320
private theorem w2304 : Window 2304 75 := Window.step (h984.add h1320) w2312
private theorem w2296 : Window 2296 76 := Window.step (h968.add h1328) w2304
private theorem w2288 : Window 2288 77 := Window.step (h968.add h1320) w2296
private theorem w2280 : Window 2280 78 := Window.step (h972.add h1308) w2288
private theorem w2272 : Window 2272 79 := Window.step (h968.add h1304) w2280
private theorem w2264 : Window 2264 80 := Window.step (h972.add h1292) w2272
private theorem w2256 : Window 2256 81 := Window.step (h972.add h1284) w2264
private theorem w2248 : Window 2248 82 := Window.step (h968.add h1280) w2256
private theorem w2240 : Window 2240 83 := Window.step (h1052.add h1188) w2248
private theorem w2232 : Window 2232 84 := Window.step (h972.add h1260) w2240
private theorem w2224 : Window 2224 85 := Window.step (h992.add h1232) w2232
private theorem w2216 : Window 2216 86 := Window.step (h984.add h1232) w2224
private theorem w2208 : Window 2208 87 := Window.step (h984.add h1224) w2216
private theorem w2200 : Window 2200 88 := Window.step (h968.add h1232) w2208
private theorem w2192 : Window 2192 89 := Window.step (h968.add h1224) w2200
private theorem w2184 : Window 2184 90 := Window.step (h1020.add h1164) w2192
private theorem w2176 : Window 2176 91 := Window.step (h1052.add h1124) w2184
private theorem w2168 : Window 2168 92 := Window.step (h1064.add h1104) w2176
private theorem w2160 : Window 2160 93 := Window.step (h972.add h1188) w2168
private theorem w2152 : Window 2152 94 := Window.step (h1064.add h1088) w2160
private theorem w2144 : Window 2144 95 := Window.step (h972.add h1172) w2152
private theorem w2136 : Window 2136 96 := Window.step (h972.add h1164) w2144
private theorem w2128 : Window 2128 97 := Window.step (h1040.add h1088) w2136
private theorem w2120 : Window 2120 98 := Window.step (h968.add h1152) w2128
private theorem w2112 : Window 2112 99 := Window.step (h1020.add h1092) w2120
private theorem w2104 : Window 2104 100 := Window.step (h1040.add h1064) w2112
private theorem w2096 : Window 2096 101 := Window.step (h972.add h1124) w2104
private theorem w2088 : Window 2088 102 := Window.step (h984.add h1104) w2096
private theorem w2080 : Window 2080 103 := Window.step (h992.add h1088) w2088
private theorem w2072 : Window 2072 104 := Window.step (h968.add h1104) w2080
private theorem w2064 : Window 2064 105 := Window.step (h972.add h1092) w2072
private theorem w2056 : Window 2056 106 := Window.step (h968.add h1088) w2064
private theorem w2048 : Window 2048 107 := Window.step (h984.add h1064) w2056
private theorem w2040 : Window 2040 108 := Window.step (h1020.add h1020) w2048
private theorem w2032 : Window 2032 109 := Window.step (h968.add h1064) w2040
private theorem w2024 : Window 2024 110 := Window.step (h972.add h1052) w2032
private theorem w2016 : Window 2016 111 := Window.step (h984.add h1032) w2024
private theorem w2008 : Window 2008 112 := Window.step (h968.add h1040) w2016
private theorem w2000 : Window 2000 113 := Window.step (h968.add h1032) w2008
private theorem w1992 : Window 1992 114 := Window.step (h972.add h1020) w2000
private theorem w1984 : Window 1984 115 := Window.step (h992.add h992) w1992
private theorem w1976 : Window 1976 116 := Window.step (h984.add h992) w1984
private theorem w1968 : Window 1968 117 := Window.step (h984.add h984) w1976
private theorem w1960 : Window 1960 118 := Window.step (h968.add h992) w1968
private theorem w1952 : Window 1952 119 := Window.step (h968.add h984) w1960
private theorem w1944 : Window 1944 120 := Window.step (h972.add h972) w1952
private theorem w1936 : Window 1936 121 := Window.step (h968.add h968) w1944

theorem paley_window : Window 1936 121 := w1936

theorem pad_large (t : ℕ) (ht : 1936 ≤ t) (hd : 8 ∣ t) : Pad 961 t := by
  have step : Pad 961 968 := Pad.single (by decide) (paley 967 (small_prime (by decide +kernel)) (by decide))
  let i := (t-1936) % 968 / 8
  have hi : i < 121 := by unfold i; omega
  have he : t = (1936+8*i)+968*((t-1936)/968) := by unfold i; omega
  rw [he]
  exact (paley_window i hi).add (step.multiple (dvd_mul_right _ _))

end MOFS

/-! ## The two uniform floors -/

namespace MOFS

theorem Pad.lower {k l n : ℕ} (h : Pad k n) (le : l ≤ k) : Pad l n := by
  induction h with
  | zero => exact .zero
  | single hs hh => exact .single (le.trans hs) hh
  | add _ _ a b => exact a.add b

theorem pad_841 (r : ℕ) (hr : Odd r) (h : 43 ≤ r) : Pad 841 (r^2-29^2) := by
  by_cases he : 53 ≤ r
  · apply Pad.lower (k := 961) _ (by decide)
    exact pad_large _ (by have := Nat.pow_le_pow_left he 2; omega) (by have := odd_sq hr; omega)
  rw [Nat.odd_iff] at hr
  have : r = 43 ∨ r = 45 ∨ r = 47 ∨ r = 49 ∨ r = 51 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact .single (by decide) (conference 503 (small_prime (by decide +kernel)) (by decide))
  · exact .single (by decide) (scale_had (conference 73 (small_prime (by decide +kernel)) (by decide)) 3)
  · exact .single (by decide) (paley 1367 (small_prime (by decide +kernel)) (by decide))
  · exact .single (by decide) (paley 1559 (small_prime (by decide +kernel)) (by decide))
  · exact .single (by decide) (paley 1759 (small_prime (by decide +kernel)) (by decide))

theorem exists_mofs_floor_841 (n : ℕ) (hmod : n % 4 = 2) (hn : 82 ≤ n) :
    ExistsBinaryMOFS n 841 := by
  let r := n/2
  have hr : Odd r := Nat.odd_iff.mpr (by unfold r; omega)
  rw [show n = 2*r by unfold r; omega]
  by_cases h : r = 41
  · rw [h]
    exact restrict (exists_mofs_prime_power_mod4_eq1 41 1 (by decide) (by decide)
      (by decide)) (by decide)
  have he : 43 ≤ r := by unfold r at *; omega
  exact mofs_border_extension (m := 29) (exists_mofs_prime_power_mod4_eq1 29 1
    (by decide) (by decide) (by decide)) (by omega) (pad_841 r hr he)

theorem pad_961 (r : ℕ) (hr : Odd r) (h : 45 ≤ r) : Pad 961 (r^2-31^2) := by
  by_cases he : 55 ≤ r
  · exact pad_large _ (by have := Nat.pow_le_pow_left he 2; omega) (by have := odd_sq hr; omega)
  rw [Nat.odd_iff] at hr
  have : r = 45 ∨ r = 47 ∨ r = 49 ∨ r = 51 ∨ r = 53 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact .single (by decide) (paley 1063 (small_prime (by decide +kernel)) (by decide))
  · exact .single (by decide) (sylvester (conference 311 (small_prime (by decide +kernel)) (by decide)))
  · exact .single (by decide) (paley 1439 (small_prime (by decide +kernel)) (by decide))
  · exact .single (by decide) (sylvester (conference 409 (small_prime (by decide +kernel)) (by decide)))
  · exact .single (by decide) (paley 1847 (small_prime (by decide +kernel)) (by decide))

theorem exists_mofs_floor_961 (n : ℕ) (hmod : n % 4 = 2) (hn : 90 ≤ n) :
    ExistsBinaryMOFS n 961 := by
  let r := n/2
  have hr : Odd r := Nat.odd_iff.mpr (by unfold r; omega)
  have he : 45 ≤ r := by unfold r; omega
  rw [show n = 2*r by unfold r; omega]
  exact mofs_border_extension (m := 31) Seed31.seed (by omega) (pad_961 r hr he)

end MOFS
