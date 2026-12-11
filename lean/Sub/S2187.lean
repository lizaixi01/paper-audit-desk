import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2187

open Audit.A1633
open Classical

theorem qc_std {K : Type} [Field K] [Fintype K] (x : K) :
    quadChar x = quadraticChar K x := by
  classical
  simp only [quadChar, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

theorem qc_zero {K : Type} [Field K] [Fintype K] (x : K) :
    quadChar x = 0 ↔ x = 0 := by
  rw [qc_std]
  exact quadraticChar_eq_zero_iff

theorem qc_mul {K : Type} [Field K] [Fintype K] (x y : K) :
    quadChar (x * y) = quadChar x * quadChar y := by
  simp only [qc_std, map_mul]

theorem qc_sign {K : Type} [Field K] [Fintype K] {x : K} (hx : x ≠ 0) :
    quadChar x = 1 ∨ quadChar x = -1 := by
  have h := quadraticChar_sq_one (F := K) hx
  rw [← qc_std] at h
  have := sq_eq_one_iff.mp h
  exact this

theorem qc_neg {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (x : K) :
    quadChar (-x) = -quadChar x := by
  have hns : ¬ IsSquare (-1 : K) := by
    rw [FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr hq
  have hm : quadChar (-1 : K) = -1 := by
    rw [qc_std]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr hns
  rw [← neg_one_mul x, qc_mul, hm, neg_one_mul]

theorem char_two_ne {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) : ringChar K ≠ 2 := by
  intro hc
  have he := FiniteField.even_card_of_char_two hc
  omega

theorem nh_frac {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (u : K) {x : K} (hx : x ≠ 0) :
    genNessHelleseth u x = (u * (quadChar x : K) + 1) / x := by
  have hcard := Fintype.one_lt_card (α := K)
  have hexp : (Fintype.card K - 1) / 2 - 1 + 1 = Fintype.card K / 2 := by omega
  have heuler : (quadChar x : K) = x ^ (Fintype.card K / 2) := by
    rw [qc_std]
    exact quadraticChar_eq_pow_of_char_ne_two' (char_two_ne hq) x
  have hinv : x ^ (Fintype.card K - 2) * x = 1 := by
    rw [← pow_succ, show Fintype.card K - 2 + 1 = Fintype.card K - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  apply (eq_div_iff hx).mpr
  unfold genNessHelleseth
  rw [add_mul, mul_assoc, ← pow_succ, hexp, ← heuler, hinv]

theorem nh_eq {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (u a x : K) (hx : x ≠ 0) (hy : x + a ≠ 0) :
    genNessHelleseth u (x + a) - genNessHelleseth u x = 0 ↔
      (u * (quadChar (x + a) : K) + 1) * x =
        (u * (quadChar x : K) + 1) * (x + a) := by
  rw [sub_eq_zero, nh_frac hq u hy, nh_frac hq u hx, div_eq_div_iff hy hx]

theorem sum_aff {K : Type} [Field K] [Fintype K]
    (f : K → ℤ) (a b : K) (ha : a ≠ 0) :
    ∑ x : K, f (a * x + b) = ∑ x : K, f x := by
  classical
  exact Equiv.sum_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)) f

theorem sum_sq_sub {K : Type} [Field K] [Fintype K]
    (hK : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0) (d : K) :
    ∑ x : K, quadraticChar K (x ^ 2 - d) =
      if d = 0 then (Fintype.card K : ℤ) - 1 else -1 := by
  classical
  have hc (x : K) :
      quadraticChar K (x ^ 2 - d) + 1 =
        ∑ y : K, if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0 := by
    simpa only [Set.toFinset_ofPred, Finset.sum_boole]
      using (quadraticChar_card_sqrts hK (x ^ 2 - d)).symm
  have ht (x : K) :
      (∑ y : K, if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0) =
        ∑ z : K, if z * (2 * x - z) = d then (1 : ℤ) else 0 := by
    apply Fintype.sum_equiv (Equiv.subLeft x)
    intro y
    change (if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0) =
      if (x - y) * (2 * x - (x - y)) = d then 1 else 0
    congr 1
    apply propext
    constructor <;> intro h <;> linear_combination -h
  have hz (z : K) :
      (∑ x : K, if z * (2 * x - z) = d then (1 : ℤ) else 0) =
        if z = 0 then (if d = 0 then (Fintype.card K : ℤ) else 0) else 1 := by
    by_cases h : z = 0
    · subst z
      by_cases hd : d = 0 <;> simp [hd, eq_comm]
    · rw [ite_eq_right h]
      calc
        _ = ∑ x : K, if (z * 2) * x + -(z ^ 2) = d then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [show z * (2 * x - z) = (z * 2) * x + -(z ^ 2) by ring]
        _ = ∑ w : K, if w = d then (1 : ℤ) else 0 :=
          sum_aff (fun w : K => if w = d then (1 : ℤ) else 0)
            (z * 2) (-(z ^ 2)) (mul_ne_zero h h2)
        _ = 1 := by simp
  have H : (∑ x : K, quadraticChar K (x ^ 2 - d)) + Fintype.card K =
      (if d = 0 then (Fintype.card K : ℤ) else 0) +
        ((Fintype.card K : ℤ) - 1) := by
    calc
      _ = ∑ x : K, (quadraticChar K (x ^ 2 - d) + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ x : K, ∑ z : K, if z * (2 * x - z) = d then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hc, ht]
      _ = ∑ z : K, ∑ x : K, if z * (2 * x - z) = d then (1 : ℤ) else 0 := Finset.sum_comm
      _ = _ := by
        simp_rw [hz]
        have hi (z : K) :
            (if z = 0 then (if d = 0 then (Fintype.card K : ℤ) else 0) else 1) =
              (if z = 0 then (if d = 0 then (Fintype.card K : ℤ) else 0) - 1 else 0) + 1 := by
          split_ifs <;> ring
        simp_rw [hi, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring
  by_cases hd : d = 0 <;> simp [hd] at H ⊢ <;> omega

theorem qc_corr {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) {a : K} (ha : a ≠ 0) :
    ∑ x : K, quadChar x * quadChar (x + a) = -1 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (char_two_ne hq)
  have hf (x : K) : x * (x + a) = (1 / 2 : K) ^ 2 * ((2 * x + a) ^ 2 - a ^ 2) := by
    field_simp
    ring
  have hs : quadraticChar K ((1 / 2 : K) ^ 2) = 1 :=
    quadraticChar_sq_one' (one_div_ne_zero h2)
  simp_rw [← qc_mul, qc_std, hf, map_mul, hs, one_mul]
  rw [sum_aff (fun y : K => quadraticChar K (y ^ 2 - a ^ 2)) 2 a h2,
    sum_sq_sub (char_two_ne hq) h2]
  simp [ha]

theorem same_sign_card {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) {a : K} (ha : a ≠ 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    4 * ((Finset.univ.filter (fun x : K =>
      quadChar x = s ∧ quadChar (x + a) = s)).card : ℤ) =
        (Fintype.card K : ℤ) - 3 := by
  classical
  have hp (x : K) :
      4 * (if quadChar x = s ∧ quadChar (x + a) = s then (1 : ℤ) else 0) =
      (1 + s * quadChar x) * (1 + s * quadChar (x + a)) -
        (if x = 0 then 1 + s * quadChar a else 0) -
        (if x = -a then 1 - s * quadChar a else 0) := by
    by_cases hx : x = 0
    · subst x
      rcases hs with rfl | rfl <;> simp [quadChar, ha]
    by_cases hy : x = -a
    · subst x
      have hz : quadChar (0 : K) = 0 := by simp [quadChar]
      rcases hs with rfl | rfl <;> simp [qc_neg hq, hz, ha]
    have hya : x + a ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hy
    rcases qc_sign hx with hxq | hxq <;>
      rcases qc_sign hya with hyq | hyq <;>
      rcases hs with rfl | rfl <;> simp [hx, hy, hxq, hyq]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset K)) (s₂ := Finset.univ)
    rfl (fun x _ => hp x)
  have hz : (∑ x : K, quadChar x) = 0 := by
    simp_rw [qc_std]
    exact quadraticChar_sum_zero (char_two_ne hq)
  have ht : (∑ x : K, quadChar (x + a)) = 0 := by
    exact (Equiv.sum_comp (Equiv.addRight a) (fun x : K => quadChar x)).trans hz
  have he (x : K) : (1 + s * quadChar x) * (1 + s * quadChar (x + a)) =
      1 + s * quadChar x + s * quadChar (x + a) + quadChar x * quadChar (x + a) := by
    rcases hs with rfl | rfl <;> ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_boole, hz, ht, qc_corr hq ha, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum
  omega

theorem special_eq {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) {a x : K} (ha : a ≠ 0)
    (hx : x ≠ 0) (hy : x + a ≠ 0) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    genNessHelleseth (s : K) (x + a) - genNessHelleseth (s : K) x = 0 ↔
      quadChar x = -s ∧ quadChar (x + a) = -s := by
  rw [nh_eq hq _ _ _ hx hy]
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (char_two_ne hq)
  rcases qc_sign hx with hxq | hxq <;>
    rcases qc_sign hy with hyq | hyq <;>
    rcases hs with rfl | rfl <;> norm_num [hxq, hyq, h2, ha, hx, hy]

theorem special_card {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) {a : K} (ha : a ≠ 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    4 * (diffCountInner (s : K) a 0 : ℤ) = (Fintype.card K : ℤ) - 3 := by
  classical
  have he : Finset.univ.filter (fun x : K =>
      x ≠ 0 ∧ x ≠ -a ∧ genNessHelleseth (s : K) (x + a) - genNessHelleseth (s : K) x = 0) =
      Finset.univ.filter (fun x : K => quadChar x = -s ∧ quadChar (x + a) = -s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x = 0
    · subst x
      rcases hs with rfl | rfl <;> simp [quadChar]
    by_cases hy : x = -a
    · subst x
      rcases hs with rfl | rfl <;> simp [quadChar]
    have hya : x + a ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hy
    rw [special_eq hq ha hx hya s hs]
    tauto
  unfold diffCountInner
  rw [he]
  exact same_sign_card hq ha (-s) (by rcases hs with rfl | rfl <;> norm_num)

theorem regular_card {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) {u a : K} (ha : a ≠ 0)
    (hu1 : u ≠ 1) (hum : u ≠ -1) :
    diffCountInner u a 0 = if quadChar (u + 1) = quadChar (u - 1) then 1 else 0 := by
  classical
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (char_two_ne hq)
  have hq1 : quadChar (1 : K) = 1 := by simp [quadChar]
  by_cases hu : u = 0
  · subst u
    have he : diffCountInner (0 : K) a 0 = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hy, he⟩ := (Finset.mem_filter.mp hx).2
      have hya : x + a ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hy
      rw [nh_eq hq _ _ _ hx hya] at he
      simp only [zero_mul, zero_add, one_mul] at he
      exact ha (by linear_combination -he)
    simpa [hq1, qc_neg hq] using he
  have hup : u + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hum
  have hun : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hden : 2 * u ≠ 0 := mul_ne_zero h2 hu
  let c : K := -a / (2 * u)
  let r : K := c * (u + 1)
  let t : K := c * (u - 1)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hden
  have hr : r ≠ 0 := mul_ne_zero hc hup
  have ht : t ≠ 0 := mul_ne_zero hc hun
  have hra : r + a = -t := by dsimp [r, t, c]; field_simp; ring
  have hta : t + a = -r := by dsimp [r, t, c]; field_simp; ring
  have hrne : r ≠ t := by
    intro h
    have he : u + 1 = u - 1 := mul_left_cancel₀ hc h
    apply h2
    linear_combination he
  have hsame : quadChar r = quadChar t ↔ quadChar (u + 1) = quadChar (u - 1) := by
    dsimp [r, t]
    rw [qc_mul, qc_mul]
    exact ⟨mul_left_cancel₀ (mt (qc_zero c).mp hc), congrArg (fun z : ℤ => quadChar c * z)⟩
  have hpr : r * (2 * u) = -a * (u + 1) := by dsimp [r, c]; field_simp
  have hpt : t * (2 * u) = -a * (u - 1) := by dsimp [t, c]; field_simp
  have he (x : K) :
      (x ≠ 0 ∧ x ≠ -a ∧ genNessHelleseth u (x + a) - genNessHelleseth u x = 0) ↔
      (x = r ∧ quadChar r = 1 ∧ quadChar t = 1) ∨
        (x = t ∧ quadChar r = -1 ∧ quadChar t = -1) := by
    constructor
    · rintro ⟨hx, hy, he⟩
      have hya : x + a ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hy
      rw [nh_eq hq _ _ _ hx hya] at he
      rcases qc_sign hx with hxq | hxq <;> rcases qc_sign hya with hyq | hyq
      · norm_num [hxq, hyq, ha, hup] at he
      · have hxr : x = r := by
          apply mul_right_cancel₀ hden
          rw [hpr]
          norm_num [hxq, hyq] at he
          linear_combination -he
        subst x
        have htq : quadChar t = 1 := by rw [hra, qc_neg hq] at hyq; omega
        exact Or.inl ⟨rfl, hxq, htq⟩
      · have hxt : x = t := by
          apply mul_right_cancel₀ hden
          rw [hpt]
          norm_num [hxq, hyq] at he
          linear_combination he
        subst x
        have hrq : quadChar r = -1 := by rw [hta, qc_neg hq] at hyq; omega
        exact Or.inr ⟨rfl, hrq, hxq⟩
      · norm_num [hxq, hyq] at he
        rcases he with he | he
        · exact (ha he).elim
        · exact (hu1 (by linear_combination -he)).elim
    · rintro (⟨rfl, hrq, htq⟩ | ⟨rfl, hrq, htq⟩)
      · have hya : r + a ≠ 0 := by rw [hra]; exact neg_ne_zero.mpr ht
        refine ⟨hr, ?_, (nh_eq hq _ _ _ hr hya).mpr ?_⟩
        · simpa [add_eq_zero_iff_eq_neg] using hya
        · have hyq : quadChar (r + a) = -1 := by rw [hra, qc_neg hq, htq]
          rw [hyq, hrq]
          norm_num
          linear_combination -hpr
      · have hya : t + a ≠ 0 := by rw [hta]; exact neg_ne_zero.mpr hr
        refine ⟨ht, ?_, (nh_eq hq _ _ _ ht hya).mpr ?_⟩
        · simpa [add_eq_zero_iff_eq_neg] using hya
        · have hyq : quadChar (t + a) = 1 := by rw [hta, qc_neg hq, hrq]; norm_num
          rw [hyq, htq]
          norm_num
          linear_combination hpt
  unfold diffCountInner
  simp_rw [he]
  rcases qc_sign hr with hrq | hrq <;> rcases qc_sign ht with htq | htq
  all_goals have hh := hsame
  all_goals norm_num [hrq, htq] at hh
  all_goals simp [hrq, htq, hh]
  all_goals solve
    | apply Finset.card_eq_one.mpr
      refine ⟨r, ?_⟩
      ext x
      simp
    | apply Finset.card_eq_one.mpr
      refine ⟨t, ?_⟩
      ext x
      simp

theorem solution : Audit.A1633.claim_8 := by
  classical
  intro K _ _ p n hp hn hcard hmod h7 u a ha
  have hq : Fintype.card K % 4 = 3 := by simpa [hcard] using hmod
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (char_two_ne hq)
  constructor
  · intro hu
    have hi : 4 * (diffCountInner u a 0 : ℤ) = (p ^ n : ℤ) - 3 := by
      rcases hu with rfl | rfl
      · simpa [hcard] using special_card hq ha 1 (Or.inl rfl)
      · simpa [hcard] using special_card hq ha (-1) (Or.inr rfl)
    have hr : 4 * (diffCountInner u a 0 : ℚ) = (p ^ n : ℚ) - 3 := by
      exact_mod_cast hi
    linarith
  constructor
  · rintro ⟨hu, hu1, hum⟩
    have he : quadChar (u + 1) ≠ quadChar (u - 1) := (Finset.mem_filter.mp hu).2
    rw [regular_card hq ha hu1 hum, ite_eq_right he]
  · intro hu
    have he : quadChar (u + 1) = quadChar (u - 1) := (Finset.mem_filter.mp hu).2
    have hu1 : u ≠ 1 := by
      intro h
      have hz : quadChar (u - 1) = 0 := (qc_zero _).mpr (sub_eq_zero.mpr h)
      have hz' := (qc_zero _).mp (he.trans hz)
      apply h2
      linear_combination hz' - h
    have hum : u ≠ -1 := by
      intro h
      have hz : quadChar (u + 1) = 0 := (qc_zero _).mpr (by rw [h]; ring)
      have hz' := (qc_zero _).mp (he.symm.trans hz)
      apply h2
      linear_combination h - hz'
    rw [regular_card hq ha hu1 hum, ite_eq_left he]

end Sub.S2187
