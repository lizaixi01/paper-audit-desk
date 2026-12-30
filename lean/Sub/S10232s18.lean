import Mathlib
import Audit.A10232
import Audit.A10232s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s18

open Audit.A10232 (V e2 cut high noise proxy)
open Audit.A10232s18 MeasureTheory ProbabilityTheory Finset Matrix

private theorem oracle_loss {p : ℕ} (b z : V p) (σ : ℝ) :
    l2Norm (idealEstimator b ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ b + z) σ - b)^2 =
    e2 (cut (b + z) (high b σ) - b) := by
  have hcut : idealEstimator b (b + z) σ = cut (b+z) (high b σ) := by
    funext i
    simp [idealEstimator, cut, high]
  rw [Matrix.one_mulVec, hcut]
  unfold l2Norm
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [e2, dotProduct, sq]

private theorem measurable_loss {p : ℕ} (b : V p) (σ : ℝ) :
    Measurable (fun z : V p => e2 (cut (b+z) (high b σ) - b)) := by
  simp only [e2, dotProduct, cut, Pi.add_apply, Pi.sub_apply]
  apply Finset.measurable_fun_sum
  intro i _
  by_cases hi : i ∈ high b σ
  · simp only [ite_eq_left hi]; fun_prop
  · simp only [ite_eq_right hi]; fun_prop

theorem solution : Audit.A10232.claim_18 ↔ Audit.A10232s18.claim_1 := by
  constructor
  · intro h p σ hσ b Ω _ P _ z hz hdist
    have law : Measure.map z P = noise p σ := by
      unfold noise
      rw [Real.toNNReal_of_nonneg hσ]
      exact hdist
    have eq := h b σ hσ
    rw [← law, integral_map hz.aemeasurable
      ((measurable_loss b σ).aestronglyMeasurable)] at eq
    simpa only [oracle_loss, proxy] using eq
  · intro h p b σ hσ
    let Q := noise p σ
    have : IsProbabilityMeasure Q := by unfold Q noise; infer_instance
    have law : Measure.map id Q =
        Measure.pi (fun _ : Fin p => gaussianReal 0 ((⟨σ,hσ⟩ : NNReal)^2)) := by
      rw [Measure.map_id]
      unfold Q noise
      rw [Real.toNNReal_of_nonneg hσ]
      rfl
    have eq := h p σ hσ b (V p) Q id measurable_id law
    simpa only [id_eq, oracle_loss, proxy] using eq

end Sub.S10232s18
