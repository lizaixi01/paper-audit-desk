import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s18

noncomputable def l2Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin p, v i ^ 2)

open Classical in
noncomputable def idealEstimator {p : ℕ} (β y : Fin p → ℝ) (σ : ℝ) : Fin p → ℝ :=
  let significantSet : Set (Fin p) := {i : Fin p | |β i| > σ}
  fun i => if i ∈ significantSet then y i else 0

def claim_1 : Prop :=
  ∀ (p : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) (β : Fin p → ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (z : Ω → Fin p → ℝ),
    Measurable z →
    MeasureTheory.Measure.map z P =
      MeasureTheory.Measure.pi
        (fun _ : Fin p => ProbabilityTheory.gaussianReal 0 ((⟨σ, hσ⟩ : NNReal) ^ 2)) →
    let X : Matrix (Fin p) (Fin p) ℝ := 1
    let y : Ω → Fin p → ℝ := fun ω => Matrix.mulVec X β + z ω
    let β_star : Ω → Fin p → ℝ := fun ω => idealEstimator β (y ω) σ
    MeasureTheory.integral P (fun ω => l2Norm (β_star ω - β) ^ 2) =
      ∑ i : Fin p, min (β i ^ 2) (σ ^ 2)

end Audit.A10232s18
