import Audit.A10907
import Audit.A10907s12
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10976

open Audit.A10907 Audit.A10907s12 MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal

private noncomputable def riced (a r : ℝ) : ℝ :=
  r * Real.exp (-(r^2+a^2)/2) * besselI0 (a*r)

private theorem angleMass (x : ℝ) :
    (∫ θ in (-π)..π, Real.exp (x * Real.cos θ)) = 2 * π * besselI0 x := by
  let f := fun θ => Real.exp (x * Real.cos θ)
  have hm : Continuous f := by unfold f; fun_prop
  have he : (∫ θ in (-π)..0, f θ) = ∫ θ in (0:ℝ)..π, f θ := by
    simpa only [f,Real.cos_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=π) f).symm
  change (∫ θ in (-π)..π, f θ) = 2 * π * ((∫ θ in (0:ℝ)..π, f θ) / π)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (-π) 0) (hm.intervalIntegrable _ π),he]
  have := Real.pi_pos
  field_simp
  ring

private theorem riceAngle (a r θ : ℝ) (hr : 0 < r) :
    ENNReal.ofReal r * (gaussianPDF a 1 (r*Real.cos θ) * gaussianPDF 0 1 (r*Real.sin θ)) =
    ENNReal.ofReal ((r * Real.exp (-(r^2+a^2)/2) / (2*π)) * Real.exp (a*r*Real.cos θ)) := by
  have hs : (r * Real.cos θ-a)^2 + (r * Real.sin θ)^2 = (r^2+a^2)-2*a*r*Real.cos θ := by
    nlinarith [congrArg (fun z => r^2*z) (Real.cos_sq_add_sin_sq θ)]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hr.le]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← add_div, ← neg_add, hs,
    show -((r^2+a^2)-2*a*r*Real.cos θ)/2 = -(r^2+a^2)/2 + a*r*Real.cos θ by ring,Real.exp_add]
  ring

private theorem ricePart (a r : ℝ) (hr : 0 < r) :
    (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r * (gaussianPDF a 1 (r*Real.cos θ) *
      gaussianPDF 0 1 (r*Real.sin θ))) = ENNReal.ofReal (riced a r) := by
  let f := fun θ => r * Real.exp (-(r^2+a^2)/2) / (2*π) * Real.exp (a*r*Real.cos θ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Set.Ioo (-π) π) := hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioo (-π) π)] f := by
    apply ae_of_all
    intro t
    simp only [Pi.zero_apply, f]
    positivity
  simp_rw [fun θ => riceAngle a r θ hr]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  congr 1
  dsimp only [f,riced]
  rw [intervalIntegral.integral_const_mul,angleMass]
  have := Real.pi_pos
  field_simp

private theorem fullRice (a : ℝ) :
    (∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (riced a r)) = 1 := by
  have mg := measurable_gaussianPDF a 1
  have mh := measurable_gaussianPDF 0 1
  have h : (∫⁻ _p, (1:ℝ≥0∞) ∂(gaussianReal a 1).prod (gaussianReal 0 1)) = 1 := by
    simp
  refine Eq.trans ?_ h
  symm
  rw [gaussianReal_of_var_ne_zero a one_ne_zero,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity mg mh,
      ← Measure.volume_eq_prod, lintegral_withDensity_eq_lintegral_mul _
        (f := fun z : ℝ × ℝ => gaussianPDF a 1 z.1 * gaussianPDF 0 1 z.2)
        (g := fun _ => (1:ℝ≥0∞)) (by fun_prop) measurable_const,
      ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [Pi.mul_apply,mul_one,polarCoord_symm_apply,smul_eq_mul]
    exact ricePart a r hr
  · apply Measurable.aemeasurable
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul]
    fun_prop

private theorem riceMass (a : ℝ) :
    (∫ r in Set.Ioi (0:ℝ), riced a r) = 1 := by
  have hi : Continuous besselI0 := by
    unfold besselI0
    fun_prop
  have hc : Continuous (riced a) := by unfold riced; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] riced a := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    change 0 ≤ r * Real.exp (-(r^2+a^2)/2) * besselI0 (a*r)
    have hp : 0 < r := hr
    refine mul_nonneg (by positivity) (div_nonneg ?_ Real.pi_pos.le)
    exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae hn hc.aestronglyMeasurable,fullRice,ENNReal.toReal_one]

private theorem marcumConn (a b : ℝ) (hb : 0 ≤ b) :
    marcum a b = marcumOne a b := by
  have hi : IntegrableOn (riced a) (Set.Ioi (0:ℝ)) := by
    by_contra hn
    have hh := riceMass a
    rw [integral_undef hn] at hh
    exact zero_ne_one hh
  have h := riceMass a
  have hd : Disjoint (Set.Ioc 0 b) (Set.Ioi b) :=
    Set.disjoint_left.mpr (fun _ ha hb' => not_lt.mpr ha.2 hb')
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb, setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hb)),
    ← intervalIntegral.integral_of_le hb] at h
  change 1 - (∫ x in (0:ℝ)..b, riced a x) = ∫ x in Set.Ioi b, riced a x
  exact sub_eq_iff_eq_add'.mpr h.symm

theorem solution : Audit.A10907.claim_12 ↔ Audit.A10907s12.claim_1 := by
  constructor
  · intro h a b c ha hb hc
    have e := h a b c ha hb hc
    have hb' : 0 ≤ a*b/Real.sqrt (a^2+2) := by positivity
    simp only [fun z => marcumConn z b hb, fun z => marcumConn z _ hb'] at e
    exact e
  · intro h a b c ha hb hc
    have hb' : 0 ≤ a*b/Real.sqrt (a^2+2) := by positivity
    simp only [fun z => marcumConn z b hb, fun z => marcumConn z _ hb']
    exact h a b c ha hb hc

end Sub.S10976
