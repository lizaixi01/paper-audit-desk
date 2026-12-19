import Audit.A3250
import Audit.A3250s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3250s7

theorem divide_coeff (a b c d : ℝ) : a * b / (c * d) = d⁻¹ * a * b * c⁻¹ := by
  rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc (a*b) d⁻¹ c⁻¹,
    mul_comm (a*b) d⁻¹, mul_assoc d⁻¹ a b]

theorem bcc_coefficients (z : ℝ) :
    (₂F₁ (1 / 4 : ℝ) (-1 / 4 : ℝ) (1 : ℝ) (z ^ 2)) =
      ∑' n : ℕ, ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ)) /
        ((ascPochhammer ℝ n).eval (1 : ℝ) * (n.factorial : ℝ)) * (z ^ 2) ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  rw [smul_eq_mul, divide_coeff]

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3250.claim_7 ↔ Audit.A3250s7.claim_1 := by
  unfold Audit.A3250.claim_7 Audit.A3250s7.claim_1 Audit.A3250s7.bccGreen
  constructor
  · intro h z hz
    rw [bcc_coefficients z]
    exact h z hz
  · intro h z hz
    rw [← bcc_coefficients z]
    exact h z hz

end Sub.S3250s7
