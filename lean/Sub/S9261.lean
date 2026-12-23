import Mathlib
import Audit.A8707

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9261

open Audit.A8707

theorem prove_claim_13 : Audit.A8707.claim_13 := by
  intro B x hB hx0 hx1
  set c : ℝ := 1 + 1 / (B - 1) with hc
  have hB1 : (0 : ℝ) < B - 1 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hc1 : 1 < c := by
    rw [hc]
    have : (0 : ℝ) < 1 / (B - 1) := by positivity
    linarith
  have hc0 : (0 : ℝ) < c := by linarith

  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log c))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log hc0] at hconv

  have hrpow : c ^ x ≤ (1 - x) + x * c := by
    rw [Real.rpow_def_of_pos hc0]
    have hmul : Real.log c * x = x * Real.log c := by ring
    rw [hmul]
    convert hconv using 1 <;> ring
  have hcm1 : c - 1 = 1 / (B - 1) := by rw [hc]; ring
  have hbound : c ^ x - 1 ≤ x / (B - 1) := by
    have h : c ^ x - 1 ≤ x * (c - 1) := by linarith [hrpow]
    rw [hcm1] at h
    have h2 : x * (1 / (B - 1)) = x / (B - 1) := by ring
    rwa [h2] at h
  have hcinv : c⁻¹ = (B - 1) / B := by
    rw [hc]
    field_simp
    ring
  have hprod : c⁻¹ * (x / (B - 1)) = (1 / B) * x := by
    rw [hcinv]
    field_simp
  have hle : c⁻¹ * (c ^ x - 1) ≤ (1 / B) * x := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc0.le)
  linarith [hle]

end Sub.S9261
