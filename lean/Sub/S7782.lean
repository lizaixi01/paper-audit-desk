import Mathlib
import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7782

open Filter Topology MeasureTheory
open scoped Interval
theorem refute_claim_5 : ¬ Audit.A7056.claim_5 := by
  intro h
  have h4 := (h 4 (by norm_num)).2.2.2 (by norm_num : (2 : ℝ) < 4)
  have e4 : Audit.A7056.H [0] 4 = Real.log 4 := by simp [Audit.A7056.H]
  have e2 : Audit.A7056.H [0] 2 = Real.log 2 := by simp [Audit.A7056.H]
  have h42 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [e4, h42, e2] at h4
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4' : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

theorem prove_claim_7 : Audit.A7056.claim_7 := by
  intro f g a hf hg ha
  rcases hf with ⟨hfD, ⟨cf, Cf, hcf0, hCf0, hF⟩, ⟨df, Df, hdf0, hdfπ, hDf0, hFy⟩⟩
  rcases hg with ⟨hgD, ⟨cg, Cg, hcg0, hCg0, hG⟩, ⟨dg, Dg, hdg0, hdgπ, hDg0, hGy⟩⟩
  have hlin : DifferentiableOn ℂ (fun z : ℂ => z * (Real.log a : ℂ)) {z : ℂ | 0 ≤ z.re} :=
    (differentiable_id.mul_const _).differentiableOn
  have hexpD : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (z * (Real.log a : ℂ))) {z : ℂ | 0 ≤ z.re} :=
    Complex.differentiable_exp.differentiableOn.comp hlin (Set.mapsTo_univ _ _)
  refine ⟨⟨hfD.add hgD, ?_, ?_⟩, ⟨hexpD, ?_, ?_⟩, ⟨hexpD.mul hfD, ?_, ?_⟩⟩
  · refine ⟨max cf cg, Cf + Cg, le_max_of_le_left hcf0, add_nonneg hCf0 hCg0, ?_⟩
    intro z hz
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have e1 : Real.exp (cf * ‖z‖) ≤ Real.exp (max cf cg * ‖z‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hz0)
    have e2 : Real.exp (cg * ‖z‖) ≤ Real.exp (max cf cg * ‖z‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hz0)
    calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ Cf * Real.exp (cf * ‖z‖) + Cg * Real.exp (cg * ‖z‖) := add_le_add (hF z hz) (hG z hz)
      _ ≤ Cf * Real.exp (max cf cg * ‖z‖) + Cg * Real.exp (max cf cg * ‖z‖) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hCf0) (mul_le_mul_of_nonneg_left e2 hCg0)
      _ = (Cf + Cg) * Real.exp (max cf cg * ‖z‖) := by ring
  · refine ⟨max df dg, Df + Dg, le_max_of_le_left hdf0, max_lt hdfπ hdgπ, add_nonneg hDf0 hDg0, ?_⟩
    intro y
    have hy0 : 0 ≤ |y| := abs_nonneg y
    have e1 : Real.exp (df * |y|) ≤ Real.exp (max df dg * |y|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
    have e2 : Real.exp (dg * |y|) ≤ Real.exp (max df dg * |y|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hy0)
    calc ‖f (y * Complex.I) + g (y * Complex.I)‖ ≤ ‖f (y * Complex.I)‖ + ‖g (y * Complex.I)‖ := norm_add_le _ _
      _ ≤ Df * Real.exp (df * |y|) + Dg * Real.exp (dg * |y|) := add_le_add (hFy y) (hGy y)
      _ ≤ Df * Real.exp (max df dg * |y|) + Dg * Real.exp (max df dg * |y|) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hDf0) (mul_le_mul_of_nonneg_left e2 hDg0)
      _ = (Df + Dg) * Real.exp (max df dg * |y|) := by ring
  · refine ⟨|Real.log a|, 1, abs_nonneg _, zero_le_one, ?_⟩
    intro z hz
    have hn : ‖Complex.exp (z * (Real.log a : ℂ))‖ = Real.exp (z.re * Real.log a) := by
      rw [Complex.norm_exp, Complex.mul_re]
      simp
    rw [hn]
    have hle : z.re * Real.log a ≤ ‖z‖ * |Real.log a| := by
      have h1 : z.re * Real.log a ≤ |z.re * Real.log a| := le_abs_self _
      have h2 : |z.re * Real.log a| = |z.re| * |Real.log a| := abs_mul _ _
      have h3 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h4 : 0 ≤ |Real.log a| := abs_nonneg _
      nlinarith
    calc Real.exp (z.re * Real.log a) ≤ Real.exp (‖z‖ * |Real.log a|) := Real.exp_le_exp.mpr hle
      _ = 1 * Real.exp (|Real.log a| * ‖z‖) := by rw [one_mul, mul_comm]
  · refine ⟨0, 1, le_refl 0, Real.pi_pos, zero_le_one, ?_⟩
    intro y
    have hn : ‖Complex.exp ((y * Complex.I) * (Real.log a : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, Complex.mul_re]
      simp
    rw [hn]
    simp
  · refine ⟨|Real.log a| + cf, Cf, add_nonneg (abs_nonneg _) hcf0, hCf0, ?_⟩
    intro z hz
    have hn : ‖Complex.exp (z * (Real.log a : ℂ))‖ = Real.exp (z.re * Real.log a) := by
      rw [Complex.norm_exp, Complex.mul_re]
      simp
    have hle : z.re * Real.log a ≤ ‖z‖ * |Real.log a| := by
      have h1 : z.re * Real.log a ≤ |z.re * Real.log a| := le_abs_self _
      have h2 : |z.re * Real.log a| = |z.re| * |Real.log a| := abs_mul _ _
      have h3 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h4 : 0 ≤ |Real.log a| := abs_nonneg _
      nlinarith
    calc ‖Complex.exp (z * (Real.log a : ℂ)) * f z‖ = ‖Complex.exp (z * (Real.log a : ℂ))‖ * ‖f z‖ := norm_mul _ _
      _ ≤ Real.exp (‖z‖ * |Real.log a|) * (Cf * Real.exp (cf * ‖z‖)) :=
          mul_le_mul (by rw [hn]; exact Real.exp_le_exp.mpr hle) (hF z hz) (norm_nonneg _) (Real.exp_pos _).le
      _ = Cf * Real.exp ((|Real.log a| + cf) * ‖z‖) := by
          have h : Real.exp (|Real.log a| * ‖z‖) * Real.exp (cf * ‖z‖) = Real.exp ((|Real.log a| + cf) * ‖z‖) := by
            rw [← Real.exp_add]; ring_nf
          rw [← h]; ring_nf
  · refine ⟨df, Df, hdf0, hdfπ, hDf0, ?_⟩
    intro y
    have hn : ‖Complex.exp ((y * Complex.I) * (Real.log a : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, Complex.mul_re]
      simp
    rw [norm_mul, hn, one_mul]
    exact hFy y

end Sub.S7782
