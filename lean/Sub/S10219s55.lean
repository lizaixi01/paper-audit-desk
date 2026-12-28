import Mathlib
import Audit.A10219
import Audit.A10219s55

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s55

open MeasureTheory ProbabilityTheory Filter Audit.A10219
open scoped Topology Classical

private noncomputable def base (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

private def squares (d : ℕ) (x : Fin d → ℝ) := ∑ i, (x i)^2

private theorem sqMeas (d : ℕ) : Measurable (squares d) := by
  unfold squares
  fun_prop

private theorem singleMoment (z : ℝ) (lt : z < 1/2) :
    (∫ x : ℝ, Real.exp (z*x^2) ∂gaussianReal 0 1) =
      Real.exp (-(Real.log (1-2*z)/2)) := by
  have pos : 0 < 1-2*z := by linarith
  have pi := Real.pi_pos
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have fn (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (z*x^2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2-z) * x^2) := by
    simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  simp_rw [fn]
  rw [integral_const_mul,integral_gaussian,Real.exp_neg]
  have r : Real.exp (Real.log (1-2*z)/2) = Real.sqrt (1-2*z) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos pos]
    congr 1
    ring
  rw [r, show Real.pi / (1/2-z) = (2 * Real.pi) / (1-2*z) by
    have : 0 < 1/2-z := by linarith
    field_simp, Real.sqrt_div (by positivity)]
  have h : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  field_simp

private theorem realMoment (d : ℕ) (z : ℝ) (lt : z < 1/2) :
    (∫ y : ℝ, Real.exp (z*y) ∂(base d).map (squares d)) =
      Real.exp (-(d:ℝ)/2 * Real.log (1 - 2*z)) := by
  rw [integral_map (sqMeas d).aemeasurable (by fun_prop)]
  simp_rw [squares,Finset.mul_sum,Real.exp_sum]
  unfold base
  rw [integral_fintype_prod_eq_pow (fun u : ℝ => Real.exp (z*u^2)),Fintype.card_fin,
    singleMoment z lt,← Real.exp_nat_mul]
  congr 1
  ring

private theorem canonical (d : ℕ) : chiLaw d ((base d).map (squares d)) := by
  have prob : IsProbabilityMeasure (base d) := by unfold base; infer_instance
  refine ⟨⟨by rw [Measure.map_apply (sqMeas d) MeasurableSet.univ];simp⟩,?_,?_⟩
  · rw [measureReal_def,Measure.map_apply (sqMeas d) measurableSet_Ici]
    have all : squares d ⁻¹' Set.Ici 0 = Set.univ := by
      ext x
      simp only [Set.mem_preimage,Set.mem_Ici,Set.mem_univ,iff_true,squares]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simp [all]
  · intro z lt
    refine ⟨?_, realMoment d z lt⟩
    by_contra bad
    have e := realMoment d z lt
    rw [integral_undef bad] at e
    exact (Real.exp_pos _).ne e

private theorem uniqueChi {d : ℕ} {μ ν : Measure ℝ} (a : chiLaw d μ) (b : chiLaw d ν) :
    μ = ν := by
  have i := a.1
  have j := b.1
  let D := {z : ℂ | z.re < 1/2}
  have analytic {ρ : Measure ℝ} (law : chiLaw d ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) D := by
    apply AnalyticOnNhd.mono analyticOnNhd_complexMGF
    intro z hz
    change z.re ∈ interior (integrableExpSet id ρ)
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Iio_mem_nhds (show z.re < 1/2 from hz))
      (fun t ht => (law.2.2 t ht).1)
  have eq : Set.EqOn (complexMGF id μ) (complexMGF id ν) D := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (analytic a) (analytic b)
      ((convex_Iio (1/2:ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := 0) (by norm_num [D])
    have r : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
      apply Filter.Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hx
      rw [complexMGF_ofReal,complexMGF_ofReal]
      exact congrArg Complex.ofReal ((a.2.2 x hx).2.trans (b.2.2 x hx).2.symm)
    rw [frequently_iff_seq_forall] at r ⊢
    obtain ⟨s,lim,agree⟩ := r
    refine ⟨fun n => (s n : ℂ), ?_, agree⟩
    rw [tendsto_nhdsWithin_iff] at lim ⊢
    exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp lim.1,
      by simpa using lim.2⟩
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  exact eq (by norm_num [D])

open Audit.A10219s55

private theorem probability (d : ℕ) (s : Set ℝ) (h : MeasurableSet s) :
    paperChiSqProb d s = ((base d).map (squares d)).real s := by
  rw [measureReal_def,Measure.map_apply (sqMeas d) h]
  rfl

theorem solution : Audit.A10219.claim_55 ↔ Audit.A10219s55.claim_1 := by
  constructor
  · intro h d ε hp lt
    rw [probability d _ (by measurability), probability d _ (by measurability)]
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · have prob := (canonical 0).1
      simp only [Nat.cast_zero, mul_zero, zero_div,neg_zero,Real.exp_zero]
      exact ⟨measureReal_le_one,measureReal_le_one⟩
    · simpa only [ge_iff_le,neg_mul,neg_div] using h d _ hd (canonical d) ε hp lt
  · intro h d μ hd law ε hp lt
    rw [uniqueChi law (canonical d)]
    have b := h d ε hp lt
    rw [probability d _ (by measurability), probability d _ (by measurability)] at b
    simpa only [ge_iff_le,neg_mul,neg_div] using b

end Sub.S10219s55
