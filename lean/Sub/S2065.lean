import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2065

open Classical in
theorem char_bridge {K : Type} [Field K] [Fintype K] (x : K) :
    Audit.A1633.quadChar x = quadraticChar K x := by
  classical
  simp only [Audit.A1633.quadChar, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

open Classical in
theorem char_neg {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (x : K) :
    quadraticChar K (-x) = -quadraticChar K x := by
  rw [← neg_one_mul x, map_mul, hm]
  ring

open Classical in
theorem quadratic_count {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (a c : K) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    (Finset.univ.filter (fun x : K =>
      x ^ 2 + a * x + c = 0 ∧
      quadraticChar K (x + a) = s ∧ quadraticChar K x = s)).card =
      if quadraticChar K (a ^ 2 - 4 * c) = 1 ∧ quadraticChar K c = -1
      then 1 else 0 := by
  classical
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsneg : -s ≠ s := by rcases hs with rfl | rfl <;> norm_num
  have htwo : (2 : K) ≠ 0 := by
    intro h
    have hn : (-1 : K) = 1 := by linear_combination -h
    have : (-1 : ℤ) = 1 := by simpa [hn] using hm.symm
    norm_num at this
  have hnecessary : ∀ x : K,
      x ^ 2 + a * x + c = 0 →
      quadraticChar K (x + a) = s → quadraticChar K x = s →
      quadraticChar K (a ^ 2 - 4 * c) = 1 ∧ quadraticChar K c = -1 := by
    intro x he hy hx
    have ht : 2 * x + a ≠ 0 := by
      intro ht
      have heq : x + a = -x := by linear_combination ht
      rw [heq, char_neg hm, hx] at hy
      exact hsneg hy
    have hd : a ^ 2 - 4 * c = (2 * x + a) ^ 2 := by
      linear_combination -4 * he
    have hc : c = -(x * (x + a)) := by linear_combination he
    constructor
    · rw [hd]
      exact quadraticChar_sq_one' ht
    · rw [hc, char_neg hm, map_mul, hx, hy, hss]
  by_cases hc : quadraticChar K (a ^ 2 - 4 * c) = 1 ∧ quadraticChar K c = -1
  · rw [ite_eq_left hc]
    have hd0 : a ^ 2 - 4 * c ≠ 0 := by
      intro h
      simpa [h] using hc.1
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hd0).mp hc.1
    let x : K := (r - a) / 2
    have he : x ^ 2 + a * x + c = 0 := by
      dsimp [x]
      field_simp
      linear_combination -hr
    have hprod : quadraticChar K x * quadraticChar K (x + a) = 1 := by
      rw [← map_mul]
      have hh : x * (x + a) = -c := by linear_combination he
      rw [hh, char_neg hm, hc.2]
      norm_num
    have hx0 : x ≠ 0 := by
      intro h
      simp [h] at hprod
    have hxy : quadraticChar K (x + a) = quadraticChar K x := by
      rcases quadraticChar_dichotomy hx0 with h | h <;>
        rw [h] at hprod ⊢ <;> linarith
    have hex : ∃ z : K, z ^ 2 + a * z + c = 0 ∧
        quadraticChar K (z + a) = s ∧ quadraticChar K z = s := by
      by_cases hx : quadraticChar K x = s
      · exact ⟨x, he, hxy.trans hx, hx⟩
      · have hn : quadraticChar K x = -s := by
          rcases quadraticChar_dichotomy hx0 with h | h <;>
            rcases hs with rfl | rfl <;> omega
        refine ⟨-(x + a), ?_, ?_, ?_⟩
        · linear_combination he
        · have hh : -(x + a) + a = -x := by ring
          rw [hh, char_neg hm, hn, neg_neg]
        · rw [char_neg hm, hxy, hn, neg_neg]
    obtain ⟨z, hz, hza, hzx⟩ := hex
    apply Finset.card_eq_one.mpr
    refine ⟨z, ?_⟩
    apply Finset.ext
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hya, hyx⟩
      have hf : (y - z) * (y + z + a) = 0 := by linear_combination hy - hz
      rcases mul_eq_zero.mp hf with h | h
      · linear_combination h
      · have hh : y = -(z + a) := by linear_combination h
        rw [hh, char_neg hm, hza] at hyx
        exact (hsneg hyx).elim
    · rintro rfl
      exact ⟨hz, hza, hzx⟩
  · rw [ite_eq_right hc]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hc (hnecessary x hx.1 hx.2.1 hx.2.2)

open Classical in
theorem quadratic_count_scaled {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (a b d : K) (s : ℤ)
    (hb : b ≠ 0) (hs : s = 1 ∨ s = -1) :
    (Finset.univ.filter (fun x : K =>
      b * x ^ 2 + b * a * x + d = 0 ∧
      quadraticChar K (x + a) = s ∧ quadraticChar K x = s)).card =
      if quadraticChar K (a ^ 2 * b ^ 2 - 4 * d * b) = 1 ∧
        quadraticChar K (d / b) = -1 then 1 else 0 := by
  classical
  have he : ∀ x : K, b * x ^ 2 + b * a * x + d = 0 ↔
      x ^ 2 + a * x + d / b = 0 := by
    intro x
    have h : b * (x ^ 2 + a * x + d / b) =
        b * x ^ 2 + b * a * x + d := by
      field_simp
    rw [← h, mul_eq_zero, or_iff_right hb]
  have hd : quadraticChar K (a ^ 2 * b ^ 2 - 4 * d * b) =
      quadraticChar K (a ^ 2 - 4 * (d / b)) := by
    have h : a ^ 2 * b ^ 2 - 4 * d * b =
        b ^ 2 * (a ^ 2 - 4 * (d / b)) := by
      field_simp
    rw [h, map_mul, quadraticChar_sq_one' hb, one_mul]
  simp_rw [he, hd]
  exact quadratic_count hm a (d / b) s hs

open Classical in
theorem solution : Audit.A1633.claim_9 := by
  classical
  intro K _ _ p n hp hn hcard hmod hsize u a b ha hb
  have hm : quadraticChar K (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, hcard, hmod]
    simp
  constructor
  · have h := quadratic_count_scaled hm a b (a * (u + 1)) 1 hb (Or.inl rfl)
    have hd : a ^ 2 * b ^ 2 - 4 * (a * (u + 1)) * b =
        a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b := by ring
    simpa only [Audit.A1633.desiredCountCase1, Audit.A1633.isDesiredCase1,
      Audit.A1633.redEqCase1, char_bridge, hd] using h
  · have h := quadratic_count_scaled hm a b (-(a * (u - 1))) (-1) hb (Or.inr rfl)
    have hd : a ^ 2 * b ^ 2 - 4 * (-(a * (u - 1))) * b =
        a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b := by ring
    have hc : quadraticChar K (-(a * (u - 1)) / b) = -1 ↔
        quadraticChar K (a * (u - 1) / b) = 1 := by
      rw [neg_div, char_neg hm]
      omega
    simp only [hd, hc] at h
    simpa only [Audit.A1633.desiredCountCase4, Audit.A1633.isDesiredCase4,
      Audit.A1633.redEqCase4, char_bridge, sub_eq_add_neg] using h

end Sub.S2065
