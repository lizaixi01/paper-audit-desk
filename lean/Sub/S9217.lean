import Mathlib
import Audit.A2581

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9217

def w507_L1680 : List (ℕ × ℕ × ℕ) := [
  (82,1680,1682), (116,1680,1684), (225,1680,1695), (260,1680,1700),
  (308,1680,1708), (378,1680,1722), (490,1680,1750), (576,1680,1776),
  (612,1680,1788), (649,1680,1801), (700,1680,1820), (819,1680,1869),
  (896,1680,1904), (950,1680,1930), (990,1680,1950), (1008,1344,1680),
  (1118,1680,2018), (1127,1680,2023), (1159,1680,2041), (1260,1680,2100),
  (1364,1680,2164), (1408,1680,2192), (1600,1680,2320), (1666,1680,2366),
  (1680,1764,2436), (1680,1885,2525), (1680,1925,2555), (1680,2052,2652),
  (1680,2106,2694), (1680,2162,2738), (1680,2240,2800), (1680,2548,3052),
  (1680,2635,3125), (1680,2700,3180), (1680,2911,3361), (1680,2926,3374),
  (1680,3150,3570), (1680,3328,3728), (1680,3404,3796), (1680,3483,3867),
  (1680,3740,4100), (1680,3857,4207), (1680,4032,4368), (1680,4250,4570),
  (1680,4554,4854), (1680,4653,4947), (1680,4756,5044), (1680,4900,5180),
  (1680,5474,5726), (1680,5760,6000), (1680,6188,6412), (1680,6615,6825),
  (1680,6956,7156), (1680,7102,7298), (1680,7254,7446)]

def w507_L2520 : List (ℕ × ℕ × ℕ) := [
  (71,2520,2521), (123,2520,2523), (174,2520,2526), (266,2520,2534),
  (390,2520,2550), (462,2520,2562), (567,2520,2583), (640,2520,2600),
  (735,2520,2625), (864,2520,2664), (918,2520,2682), (1050,2520,2730),
  (1150,2520,2770), (1241,2520,2809), (1344,2520,2856), (1425,2520,2895),
  (1485,2520,2925), (1512,2016,2520), (1568,2520,2968), (1677,2520,3027),
  (1802,2520,3098), (1890,2520,3150), (2046,2520,3246), (2112,2520,3288),
  (2233,2520,3367), (2275,2520,3395), (2400,2520,3480), (2499,2520,3549),
  (2520,2646,3654), (2520,2750,3730), (2520,3078,3978), (2520,3159,4041),
  (2520,3243,4107), (2520,3360,4200), (2520,3515,4325), (2520,3569,4369),
  (2520,3658,4442), (2520,3822,4578), (2520,4050,4770), (2520,4186,4886),
  (2520,4389,5061), (2520,4576,5224), (2520,4725,5355), (2520,4992,5592),
  (2520,5106,5694), (2520,5390,5950), (2520,5610,6150), (2520,6048,6552),
  (2520,6235,6725), (2520,6375,6855), (2520,6831,7281), (2520,7134,7566),
  (2520,7350,7770)]

def w507_pairs_lo : List (ℕ × ℕ) := [
  (71,2521), (123,2523), (174,2526), (266,2534), (390,2550),
  (462,2562), (567,2583), (640,2600), (735,2625), (864,2664),
  (918,2682), (1050,2730), (1150,2770), (1241,2809), (1344,2856),
  (1425,2895), (1485,2925), (1568,2968), (1677,3027), (1802,3098),
  (1890,3150), (2046,3246), (2112,3288), (2233,3367), (2275,3395),
  (2400,3480), (2499,3549)]

def w507_pairs_hi : List (ℕ × ℕ) := [
  (2646,3654), (2750,3730), (3078,3978), (3159,4041), (3243,4107),
  (3360,4200), (3515,4325), (3569,4369), (3658,4442), (3822,4578),
  (4050,4770), (4186,4886), (4389,5061), (4576,5224), (4725,5355),
  (4992,5592), (5106,5694), (5390,5950), (5610,6150), (6048,6552),
  (6235,6725), (6375,6855), (6831,7281), (7134,7566), (7350,7770)]

def w507_U : List ℕ := [
  420, 432, 450, 480, 490, 504, 540, 560, 588, 600,
  630, 648, 672, 700, 720, 756, 784, 800, 810, 840,
  864, 882, 900, 980, 1008, 1050, 1080, 1120, 1134, 1176,
  1200, 1260, 1296, 1350, 1400, 1440, 1470, 1512, 1568, 1620,
  1680, 1764, 1800, 1890, 1960, 2016, 2100, 2160, 2268, 2352,
  2400, 2450]

theorem w507_L1680_nodup : w507_L1680.Nodup := by
  norm_num [w507_L1680, List.nodup_cons]

theorem w507_fact (p : ℕ) : (2520 ^ 2).factorization p =
    (if p = 2 then 6 else if p = 3 then 4 else if p = 5 then 2
      else if p = 7 then 2 else 0) := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have he : (2520 : ℕ) ^ 2 = 2 ^ 6 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2 := by norm_num
  rw [he, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    h2.factorization_pow, h3.factorization_pow, h5.factorization_pow,
    h7.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem w507_form {u : ℕ} (hu : u ∣ 2520 ^ 2) (hu0 : u ≠ 0) :
    ∃ i j k l, i ≤ 6 ∧ j ≤ 4 ∧ k ≤ 2 ∧ l ≤ 2 ∧ u = 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l := by
  have hle := (Nat.factorization_le_iff_dvd hu0 (by norm_num)).mpr hu
  refine ⟨u.factorization 2, u.factorization 3, u.factorization 5,
    u.factorization 7, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := hle 2; rw [w507_fact] at hh; simpa using hh
  · have hh := hle 3; rw [w507_fact] at hh; simpa using hh
  · have hh := hle 5; rw [w507_fact] at hh; simpa using hh
  · have hh := hle 7; rw [w507_fact] at hh; simpa using hh
  · apply Nat.eq_of_factorization_eq hu0 (by positivity)
    intro p
    have hp_le := hle p
    rw [w507_fact] at hp_le
    have h2 : Nat.Prime 2 := by norm_num
    have h3 : Nat.Prime 3 := by norm_num
    have h5 : Nat.Prime 5 := by norm_num
    have h7 : Nat.Prime 7 := by norm_num
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      h2.factorization_pow, h3.factorization_pow, h5.factorization_pow,
      h7.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hp2 : p = 2
    · subst hp2; norm_num
    by_cases hp3 : p = 3
    · subst hp3; norm_num
    by_cases hp5 : p = 5
    · subst hp5; norm_num
    by_cases hp7 : p = 7
    · subst hp7; norm_num
    have hup : u.factorization p = 0 := by
      simp [hp2, hp3, hp5, hp7] at hp_le
      omega
    simp [hup, show ¬(2 : ℕ) = p from fun hh => hp2 hh.symm,
      show ¬(3 : ℕ) = p from fun hh => hp3 hh.symm,
      show ¬(5 : ℕ) = p from fun hh => hp5 hh.symm,
      show ¬(7 : ℕ) = p from fun hh => hp7 hh.symm]

theorem w507_u_mem {u : ℕ} (hu_dvd : u ∣ 2520 ^ 2) (hu_ge : 406 ≤ u)
    (hu_lt : u < 2520) (hu_even : Even u)
    (hv : ∃ v, u * v = 6350400 ∧ Even v) : u ∈ w507_U := by
  have hu_pos : 0 < u := by omega
  obtain ⟨i, j, k, l, hi, hj, hk, hl, hu_eq⟩ := w507_form hu_dvd hu_pos.ne'
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [pow_zero, one_mul] at hu_eq
      have ho : Odd (3 ^ j * 5 ^ k * 7 ^ l) :=
        ((Odd.pow (show Odd 3 by norm_num)).mul
          (Odd.pow (show Odd 5 by norm_num))).mul
          (Odd.pow (show Odd 7 by norm_num))
      obtain ⟨m, hm⟩ := hu_even
      obtain ⟨n, hn⟩ := ho
      omega
    · exact hpos
  have hi5 : i ≤ 5 := by
    by_contra hge
    push Not at hge
    have hi6 : i = 6 := by omega
    subst hi6
    obtain ⟨w, hw⟩ : ∃ w, u = 64 * w :=
      ⟨3 ^ j * 5 ^ k * 7 ^ l, by rw [hu_eq]; ring⟩
    obtain ⟨v, huv, hv_even⟩ := hv
    obtain ⟨v1, hv1⟩ := hv_even
    rw [hw, hv1] at huv
    ring_nf at huv
    omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    interval_cases l <;> norm_num at hu_eq <;> subst hu_eq <;>
    norm_num at hu_ge <;> norm_num at hu_lt <;> norm_num [w507_U]

theorem w507_pairs_lo_of_u {y c u : ℕ} (hu : u ∈ w507_U)
    (hu_def : u = c - y) (huv : u * (c + y) = 6350400) (hyc : y < c)
    (hy_le : y ≤ 2520) : (y, c) ∈ w507_pairs_lo := by
  simp only [w507_U, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [w507_pairs_lo, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] <;> grind

theorem w507_pairs_hi_of_u {y c u : ℕ} (hu : u ∈ w507_U)
    (hu_def : u = c - y) (huv : u * (c + y) = 6350400) (hyc : y < c)
    (hy_ge : 2520 ≤ y) : (y, c) ∈ w507_pairs_hi := by
  simp only [w507_U, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [w507_pairs_hi, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] <;> grind

theorem w507_leg_u {y c : ℕ} (hy : 0 < y) (hc : c ≤ 7824)
    (h : 2520 ^ 2 + y ^ 2 = c ^ 2) :
    ∃ u, u ∈ w507_U ∧ u = c - y ∧ u * (c + y) = 6350400 ∧ y < c := by
  have hyc : y < c := by
    by_contra hge
    push Not at hge
    have hle := Nat.pow_le_pow_left hge 2
    have hpos : (0 : ℕ) < 2520 ^ 2 := by norm_num
    omega
  obtain ⟨u, hu_def⟩ : ∃ u, u = c - y := ⟨c - y, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = c + y := ⟨c + y, rfl⟩
  have huv : u * v = 2520 ^ 2 := by
    have hc_eq : c = y + u := by omega
    have hv_eq : v = 2 * y + u := by omega
    rw [hc_eq] at h
    rw [hv_eq]
    ring_nf at h ⊢
    omega
  have huv2 : u * v = 6350400 := by rw [huv]; norm_num
  have hu_dvd : u ∣ 2520 ^ 2 := ⟨v, huv.symm⟩
  have hu_pos : 0 < u := by omega
  have huv_lt : u < v := by omega
  have hu_lt : u < 2520 := by
    by_contra hge
    push Not at hge
    have hlt : 2520 * 2521 ≤ u * v :=
      Nat.mul_le_mul hge (by omega)
    rw [huv] at hlt
    norm_num at hlt
  have hu_ge : 406 ≤ u := by
    by_contra hlt
    push Not at hlt
    have hv_le : v ≤ 15647 := by omega
    have hle : u * v ≤ 405 * 15647 := Nat.mul_le_mul (by omega) hv_le
    rw [huv] at hle
    norm_num at hle
  have hu_even : Even u := by
    rcases Nat.even_or_odd u with he | ho
    · exact he
    have ho_copy := ho
    obtain ⟨k, hk⟩ := ho
    have hv_odd : Odd v := ⟨k + y, by omega⟩
    obtain ⟨m, hm⟩ := ho_copy.mul hv_odd
    rw [huv] at hm
    have hnum : (2520 : ℕ) ^ 2 = 6350400 := by norm_num
    omega
  have hv_even : Even v := by
    obtain ⟨m, hm⟩ := hu_even
    exact ⟨m + y, by omega⟩
  exact ⟨u, w507_u_mem hu_dvd hu_ge hu_lt hu_even ⟨v, huv2, hv_even⟩, hu_def,
    by rw [← hv_def]; exact huv2, hyc⟩

theorem w507_leg_lo {y c : ℕ} (hy : 0 < y) (hc : c ≤ 7824)
    (h : 2520 ^ 2 + y ^ 2 = c ^ 2) (hy_le : y ≤ 2520) :
    (y, c) ∈ w507_pairs_lo := by
  obtain ⟨u, hu, hu_def, huv, hyc⟩ := w507_leg_u hy hc h
  exact w507_pairs_lo_of_u hu hu_def huv hyc hy_le

theorem w507_leg_hi {y c : ℕ} (hy : 0 < y) (hc : c ≤ 7824)
    (h : 2520 ^ 2 + y ^ 2 = c ^ 2) (hy_ge : 2520 ≤ y) :
    (y, c) ∈ w507_pairs_hi := by
  obtain ⟨u, hu, hu_def, huv, hyc⟩ := w507_leg_u hy hc h
  exact w507_pairs_hi_of_u hu hu_def huv hyc hy_ge

theorem w507_even_sq {a b c : ℕ} (h : a ^ 2 + b ^ 2 = (2 * c) ^ 2) :
    ∃ a1 b1, a = 2 * a1 ∧ b = 2 * b1 ∧ a1 ^ 2 + b1 ^ 2 = c ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, a = 2 * x ∨ a = 2 * x + 1 := ⟨a / 2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, b = 2 * y ∨ b = 2 * y + 1 := ⟨b / 2, by omega⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first
      | exact ⟨x, y, rfl, rfl, by ring_nf at h ⊢; omega⟩
      | (exfalso; ring_nf at h; omega)

theorem w507_dvd3_sq {a b c : ℕ} (h : a ^ 2 + b ^ 2 = (3 * c) ^ 2) :
    ∃ a1 b1, a = 3 * a1 ∧ b = 3 * b1 ∧ a1 ^ 2 + b1 ^ 2 = c ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, a = 3 * x ∨ a = 3 * x + 1 ∨ a = 3 * x + 2 :=
    ⟨a / 3, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, b = 3 * y ∨ b = 3 * y + 1 ∨ b = 3 * y + 2 :=
    ⟨b / 3, by omega⟩
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
      | exact ⟨x, y, rfl, rfl, by ring_nf at h ⊢; omega⟩
      | (exfalso; ring_nf at h; omega)

theorem w507_dvd7_sq {a b c : ℕ} (h : a ^ 2 + b ^ 2 = (7 * c) ^ 2) :
    ∃ a1 b1, a = 7 * a1 ∧ b = 7 * b1 ∧ a1 ^ 2 + b1 ^ 2 = c ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, a = 7 * x ∨ a = 7 * x + 1 ∨ a = 7 * x + 2 ∨
      a = 7 * x + 3 ∨ a = 7 * x + 4 ∨ a = 7 * x + 5 ∨ a = 7 * x + 6 :=
    ⟨a / 7, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, b = 7 * y ∨ b = 7 * y + 1 ∨ b = 7 * y + 2 ∨
      b = 7 * y + 3 ∨ b = 7 * y + 4 ∨ b = 7 * y + 5 ∨ b = 7 * y + 6 :=
    ⟨b / 7, by omega⟩
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨x, y, rfl, rfl, by ring_nf at h ⊢; omega⟩
      | (exfalso; ring_nf at h; omega)

theorem w507_hyp {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : a ^ 2 + b ^ 2 = 2520 ^ 2) : a = 1512 ∧ b = 2016 := by
  obtain ⟨a1, b1, rfl, rfl, h1⟩ :=
    w507_even_sq (c := 1260) (h.trans (by norm_num))
  obtain ⟨a2, b2, rfl, rfl, h2⟩ :=
    w507_even_sq (c := 630) (h1.trans (by norm_num))
  obtain ⟨a3, b3, rfl, rfl, h3⟩ :=
    w507_even_sq (c := 315) (h2.trans (by norm_num))
  obtain ⟨a4, b4, rfl, rfl, h4⟩ :=
    w507_dvd3_sq (c := 105) (h3.trans (by norm_num))
  obtain ⟨a5, b5, rfl, rfl, h5⟩ :=
    w507_dvd7_sq (c := 15) (h4.trans (by norm_num))
  have hab5 : a5 ≤ b5 := by omega
  have hb5_le : b5 ≤ 15 := by nlinarith [h5]
  have hb5_ge : 11 ≤ b5 := by nlinarith [h5, hab5]
  have ha5_le : a5 ≤ 15 := hab5.trans hb5_le
  have key : a5 = 9 ∧ b5 = 12 := by
    interval_cases b5 <;> interval_cases a5 <;> norm_num at h5 <;> norm_num at ha
    norm_num
  obtain ⟨rfl, rfl⟩ := key
  norm_num

theorem w507_deg1680 {S : List (ℕ × ℕ × ℕ)}
    (hS : Audit.A2581.completeEdges 7824 S) :
    55 ≤ Audit.A2581.degree S 1680 := by
  show 55 ≤ (S.filter (fun t => t.1 == 1680 || t.2.1 == 1680 ||
    t.2.2 == 1680)).length
  have hsub : w507_L1680.toFinset ⊆
      (S.filter (fun t => t.1 == 1680 || t.2.1 == 1680 ||
        t.2.2 == 1680)).toFinset := by
    intro t ht
    simp only [List.mem_toFinset] at ht ⊢
    rw [List.mem_filter]
    simp only [w507_L1680, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨(hS.2 _ _ _).mpr
        ⟨by norm_num [Audit.A2581.Trip, Audit.A2581.Py], by norm_num⟩,
        by norm_num⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup w507_L1680_nodup] at hcard
  have hle := List.toFinset_card_le
    (l := S.filter (fun t => t.1 == 1680 || t.2.1 == 1680 || t.2.2 == 1680))
  have hlen : w507_L1680.length = 55 := rfl
  omega

theorem w507_deg2520 {S : List (ℕ × ℕ × ℕ)}
    (hS : Audit.A2581.completeEdges 7824 S) :
    Audit.A2581.degree S 2520 ≤ 53 := by
  show (S.filter (fun t => t.1 == 2520 || t.2.1 == 2520 ||
    t.2.2 == 2520)).length ≤ 53
  have hsub : (S.filter (fun t => t.1 == 2520 || t.2.1 == 2520 ||
        t.2.2 == 2520)).toFinset ⊆ w507_L2520.toFinset := by
    intro t ht
    simp only [List.mem_toFinset] at ht ⊢
    rw [List.mem_filter] at ht
    obtain ⟨htS, hbool⟩ := ht
    obtain ⟨a, b, c⟩ := t
    obtain ⟨htrip, hab⟩ := (hS.2 a b c).mp htS
    obtain ⟨⟨ha, hb, hcpos, hsq⟩, ha7824, hb7824, hc7824⟩ := htrip
    simp only [Bool.or_eq_true, beq_iff_eq] at hbool
    rcases hbool with (rfl | rfl) | rfl
    · have hpair := w507_leg_hi hb hc7824 hsq hab
      simp only [w507_pairs_hi, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w507_L2520]
    · have hpair := w507_leg_lo ha hc7824 (by rw [add_comm]; exact hsq) hab
      simp only [w507_pairs_lo, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w507_L2520]
    · obtain ⟨rfl, rfl⟩ := w507_hyp ha hab hsq
      simp [w507_L2520]
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hS.1.filter _)] at hcard
  have hle := List.toFinset_card_le (l := w507_L2520)
  have hlen : w507_L2520.length = 53 := rfl
  omega

theorem refute_claim_8 : ¬ Audit.A2581.claim_8 := by
  intro h
  obtain ⟨S, R, hS, _, _, _, _, _, _, hmax⟩ := h.1
  have h1 := w507_deg1680 hS
  have h2 := w507_deg2520 hS
  have h3 := hmax 1680
  omega

end Sub.S9217
