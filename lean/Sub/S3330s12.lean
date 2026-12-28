import Mathlib
import Audit.A3330
import Audit.A3330s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s12

private theorem log_bound_aux {p : ℝ} (hp : 1 < p) :
    1 < -p * Real.log (1 - p⁻¹) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hi : 0 < p⁻¹ := inv_pos.mpr hp0
  have hu : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hl := Real.log_lt_sub_one_of_pos (sub_pos.mpr hu) (by linarith)
  have hm := mul_lt_mul_of_pos_left hl hp0
  nlinarith only [hm, mul_inv_cancel₀ hp0.ne']

private theorem ordered_balance_aux {a b c u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hac : a < c)
    (he : u * (b - a) = v * (c - b)) : c > b ∧ b > a := by
  have huv := (add_pos hu hv).le
  constructor
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ huv
    nlinarith only [he, mul_pos hu (sub_pos.mpr hac)]
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ huv
    nlinarith only [he, mul_pos hv (sub_pos.mpr hac)]

private theorem split_bound_aux {b t e x : ℝ}
    (hb : 0 < b) (ht : 1 < t) (hx0 : 0 ≤ x) (hx : x ≤ 1)
    (he : 2 * b < e) (h : b / t < e / (1 + x)) :
    e / (1 + x) > b ∧ b > b / t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hx1 : 0 < 1 + x := by positivity
  have hu := add_pos_of_pos_of_nonneg (sub_pos.mpr he)
    (mul_nonneg hb.le (sub_nonneg.mpr hx))
  have hv := mul_pos (mul_pos (div_pos hb ht0) (sub_pos.mpr ht)) hx1
  apply ordered_balance_aux hu hv h
  field_simp
  <;> ring

theorem solution : Audit.A3330.claim_12 ↔ Audit.A3330s12.claim_1 := by
  unfold Audit.A3330.claim_12 Audit.A3330s12.claim_1
  simp only [Audit.A3330s12.q_val, one_div]
  constructor
  · intro h r k b hr hb he
    have hr1 : 1 ≤ r := by omega
    have hp : 1 < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) (by omega)
    have hq : 0 < 1 - ((2 : ℝ) ^ r)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
    have hq1 : 1 - ((2 : ℝ) ^ r)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
    exact split_bound_aux hb (log_bound_aux hp) (pow_nonneg hq.le k)
      (pow_le_one₀ hq.le hq1) he (h r hr1 b hb k he)
  · intro h r hr b hb k he
    by_cases hr2 : 2 ≤ r
    · obtain ⟨hu, hl⟩ := h r k b hr2 hb he
      exact lt_trans hl hu
    · have hr1 : r = 1 := by omega
      subst r
      have ht := log_bound_aux (show 1 < (2 : ℝ) ^ 1 by norm_num)
      have hq : 0 ≤ 1 - ((2 : ℝ) ^ 1)⁻¹ := by norm_num
      have hx : (1 - ((2 : ℝ) ^ 1)⁻¹) ^ k ≤ 1 :=
        pow_le_one₀ hq (by norm_num)
      have hx1 : 0 < 1 + (1 - ((2 : ℝ) ^ 1)⁻¹) ^ k :=
        add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hq k)
      apply lt_trans (div_lt_self hb ht)
      apply (lt_div_iff₀ hx1).mpr
      nlinarith only [he, mul_le_mul_of_nonneg_left hx hb.le]

end Sub.S3330s12
