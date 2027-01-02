import Mathlib
import Audit.A10234
import Audit.A10234s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s6

private lemma dv_eq_dVar {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Audit.A10234.Vec p) :
    Audit.A10234.dv μ X = Audit.A10234s6.dVar μ X := by
  unfold Audit.A10234.dv Audit.A10234s6.dVar
    Audit.A10234.popV2 Audit.A10234s6.distanceVarianceSq
  congr 1
  have hvol :
      (MeasureTheory.volume : MeasureTheory.Measure (Audit.A10234.Pairs p p)) =
        (MeasureTheory.volume : MeasureTheory.Measure (Audit.A10234s6.Euclid p × Audit.A10234s6.Euclid p)) := rfl
  rw [hvol]
  congr 1
  ext z
  unfold Audit.A10234.powerD Audit.A10234.gap Audit.A10234.joint Audit.A10234.fc
    Audit.A10234.ph Audit.A10234.invK Audit.A10234.cd
    Audit.A10234s6.jointChar Audit.A10234s6.charFun Audit.A10234s6.coefficient
  have h1 : ∀ t : Audit.A10234.Vec p,
      (∫ w, Complex.exp (Complex.I * (inner ℝ (X w) t : ℂ)) ∂μ) =
        ∫ w, Complex.exp (Complex.I * (inner ℝ t (X w) : ℂ)) ∂μ := by
    intro t
    congr 1; ext w
    rw [real_inner_comm]
  have h2 :
      (∫ w, Complex.exp (Complex.I * (inner ℝ (X w) z.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ (X w) z.2 : ℂ)) ∂μ) =
      ∫ w, Complex.exp (Complex.I * ((inner ℝ z.1 (X w) + inner ℝ z.2 (X w) : ℝ) : ℂ)) ∂μ := by
    congr 1; ext w
    rw [← Complex.exp_add, real_inner_comm z.1 (X w), real_inner_comm z.2 (X w)]
    push_cast
    ring_nf
  have hrp : ∀ t : Audit.A10234.Vec p, ‖t‖ ^ ((p : ℝ) + 1) = ‖t‖ ^ (p + 1) := by
    intro t
    rw [show (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hcd : Real.pi.rpow ((1 + (p : ℝ)) / 2) / Real.Gamma ((1 + (p : ℝ)) / 2) =
      Real.pi ^ (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2) := by
    rw [show (1 + (p : ℝ)) / 2 = ((p : ℝ) + 1) / 2 by ring]; rfl
  rw [h1 z.1, h1 z.2, h2, hrp z.1, hrp z.2, show (1 : ℝ) + (p : ℝ) = (p : ℝ) + 1 by ring]
  change _ * (1 / ‖z.1‖ ^ (p + 1) * (1 / ‖z.2‖ ^ (p + 1))) /
      ((Real.pi.rpow (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2)) *
       (Real.pi.rpow (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2))) = _
  have hpow : Real.pi.rpow (((p : ℝ) + 1) / 2) = Real.pi ^ (((p : ℝ) + 1) / 2) := rfl
  rw [hpow]
  ring

private lemma int_iff_ffm {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {X : Ω → Audit.A10234.Vec p} (hX : Measurable X) :
    MeasureTheory.Integrable X μ ↔ Audit.A10234s6.finiteFirstMoment μ X :=
  (MeasureTheory.integrable_norm_iff hX.aestronglyMeasurable).symm

private lemma indep_iff_indepVars {p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {X Y : Ω → Audit.A10234.Vec p} :
    ProbabilityTheory.IndepFun X Y μ ↔ Audit.A10234s6.independentVars μ X Y :=
  ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul

theorem solution : Audit.A10234.claim_6 ↔ Audit.A10234s6.claim_1 := by
  constructor
  · intro h p hp Ω _ μ hμ X Y hX hY hFX hFY
    have hIX := (int_iff_ffm μ hX).mpr hFX
    have hIY := (int_iff_ffm μ hY).mpr hFY
    rcases h p hp Ω μ hμ X hX hIX with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      rw [← dv_eq_dVar] at h0
      exact MeasureTheory.ae_iff.mp (h1 h0)
    · intro a b C
      rw [← dv_eq_dVar, ← dv_eq_dVar]
      exact h2 a b C
    · intro hind
      rw [← dv_eq_dVar, ← dv_eq_dVar, ← dv_eq_dVar]
      exact h3 Y hY hIY ((indep_iff_indepVars μ).mpr hind)
  · intro h p hp Ω _ μ hμ X hX hIX
    have hFX := (int_iff_ffm μ hX).mp hIX
    rcases h p hp μ hμ X X hX hX hFX hFX with ⟨h1, h2, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      rw [dv_eq_dVar] at h0
      exact MeasureTheory.ae_iff.mpr (h1 h0)
    · intro a b C
      rw [dv_eq_dVar, dv_eq_dVar]
      exact h2 a b C
    · intro Y hY hIY hind
      have hFY := (int_iff_ffm μ hY).mp hIY
      have h3 := (h p hp μ hμ X Y hX hY hFX hFY).2.2
      rw [dv_eq_dVar, dv_eq_dVar, dv_eq_dVar]
      exact h3 ((indep_iff_indepVars μ).mp hind)

end Sub.S10234s6
