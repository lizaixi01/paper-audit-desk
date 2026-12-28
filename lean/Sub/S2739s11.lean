import Mathlib
import Audit.A2739
import Audit.A2739s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s11

open MeasureTheory Audit.A2739 Audit.A2739s11

private theorem density_mem {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ρ : Ω → ℝ}
    {f : Ω → ℝ} (hr : Measurable ρ) (hn : ∀ s, 0 ≤ ρ s) (hf : InLrho2 Ω μ ρ f) :
    MemLp f 2 (auditWeight μ (fun s => Real.toNNReal (ρ s))) := by
  have hm := hf.1
  have hr' : Measurable (fun s => Real.toNNReal (ρ s)) := continuous_real_toNNReal.measurable.comp hr
  have hi : Integrable (fun s => ρ s * |f s| ^ 2) μ := by
    refine ⟨hr.aestronglyMeasurable.mul (hm.norm.pow 2), ?_⟩
    apply (hasFiniteIntegral_iff_ofReal _).mpr
    · exact hf.2
    · exact Filter.Eventually.of_forall fun s => mul_nonneg (hn s) (sq_nonneg _)
  unfold auditWeight
  apply (memLp_two_iff_integrable_sq (hm.mono_ac (withDensity_absolutelyContinuous _ _))).mpr
  rw [integrable_withDensity_iff_integrable_smul hr']
  change Integrable (fun s => (Real.toNNReal (ρ s) : ℝ) * (f s) ^ 2) μ
  simpa only [Real.coe_toNNReal _ (hn _),sq_abs] using hi

private theorem unit_mem {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : InLrho2 Ω μ (fun _ => 1) f := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  simp only [one_mul, sq_abs]
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun s => sq_nonneg (f s))).mp hi.2

private theorem transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (a A : ℝ) (ha : a < A)
    (f g : Ω → ℝ) (h : Audit.A2739s11.claim_1)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hb : ∀ᵐ s ∂μ, a * g s ≤ f s ∧ f s ≤ A * g s) :
    0 ≤ ∫ t, auditCond a A f g t ∂μ := by
  exact (h Ω μ (fun _ => 1) measurable_const (fun _ => zero_le_one) f g a A ha
    (unit_mem hf) (unit_mem hg)).2 hb

theorem solution : Audit.A2739.claim_11 ↔ Audit.A2739s11.claim_1 := by
  constructor
  · intro h Ω _ μ ρ hr hn f g a A ha hf hg
    constructor
    · intro hb
      have hr' : Measurable (fun s => Real.toNNReal (ρ s)) := continuous_real_toNNReal.measurable.comp hr
      have z := (h Ω μ a A ha f g hb).1 _ hr' (density_mem hr hn hf) (density_mem hr hn hg)
      unfold auditWeight at z
      rw [integral_withDensity_eq_integral_smul hr'] at z
      have eq : (fun s => Real.toNNReal (ρ s) • auditCond a A f g s) =
          fun s => (A * g s - f s) * (f s - a * g s) * ρ s := by
        funext s
        change (Real.toNNReal (ρ s) : ℝ) * ((A * g s - f s) * (f s - a * g s)) = _
        rw [Real.coe_toNNReal _ (hn s),mul_comm]
      rwa [eq] at z
    · intro hb
      apply integral_nonneg_of_ae
      filter_upwards [hb] with s hs
      exact mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)
  · intro h T _ μ a A ha f g hb
    refine ⟨fun w _ hf hg => transfer _ a A ha f g h hf hg ?_, fun hf hg => transfer μ a A ha f g h hf hg hb⟩
    exact (withDensity_absolutelyContinuous μ _).ae_le hb

end Sub.S2739s11
