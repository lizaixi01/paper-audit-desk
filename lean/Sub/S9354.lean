import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9354

theorem prove_claim_25 : Audit.A3722.claim_25 := by
  intro a b k1 k2 ha hb hk1 hk2 hcond hle
  set x : ℝ := (2 : ℝ) ^ k1 with hx
  set y : ℝ := (2 : ℝ) ^ k2 with hy
  have hxpos : 0 < x := Real.rpow_pos_of_pos (by norm_num) k1
  have hypos : 0 < y := Real.rpow_pos_of_pos (by norm_num) k2
  have hxy : x ≤ y :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have hlog : Real.logb 2 (a / b) ≤ 2 * k1 := by
    rw [Real.logb_div ha.ne' hb.ne']
    linarith
  have hab : a / b ≤ (2 : ℝ) ^ (2 * k1) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (div_pos ha hb)).mp hlog
  have hsq : (2 : ℝ) ^ (2 * k1) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast ((2 : ℝ) ^ k1) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [hsq] at hab
  have ha_le : a ≤ b * x ^ 2 := by
    rw [div_le_iff₀ hb] at hab
    linarith [hab]
  have hkey : a / (x * y) ≤ b := by
    rw [div_le_iff₀ (mul_pos hxpos hypos)]
    calc a ≤ b * x ^ 2 := ha_le
      _ ≤ b * (x * y) := by
          apply mul_le_mul_of_nonneg_left _ hb.le
          nlinarith [hxy, hxpos]
  have hneg1 : (2 : ℝ) ^ (-k1) = x⁻¹ := by
    rw [hx, Real.rpow_neg (by norm_num)]
  have hneg2 : (2 : ℝ) ^ (-k2) = y⁻¹ := by
    rw [hy, Real.rpow_neg (by norm_num)]
  rw [hneg1, hneg2]
  have hdiff : (0 : ℝ) ≤ (y⁻¹ * a + y * b) - (x⁻¹ * a + x * b) := by
    have heq : (y⁻¹ * a + y * b) - (x⁻¹ * a + x * b) =
        (y - x) * (b - a / (x * y)) := by
      field_simp
      ring
    rw [heq]
    exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hkey)
  linarith

end Sub.S9354
