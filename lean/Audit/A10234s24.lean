import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s24

noncomputable def cpConst (p : ℕ) : ℝ :=
  Real.rpow Real.pi ((1 + (p : ℝ)) / 2) /
    Real.Gamma ((1 + (p : ℝ)) / 2)

noncomputable def gFunc (p : ℕ) (hp : 0 < p) (y : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin p)) y,
    (1 - Real.cos (z ⟨0, hp⟩)) /
      Real.rpow ‖z‖ (1 + (p : ℝ)) ∂(MeasureTheory.volume)

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : 0 < p),
    (∀ y : ℝ, 0 < y → |gFunc p hp y| ≤ cpConst p) ∧
    Filter.Tendsto (fun y : ℝ => gFunc p hp y)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)

end Audit.A10234s24
