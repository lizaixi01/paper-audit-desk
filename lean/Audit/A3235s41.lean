import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s41

open Filter MeasureTheory Set

private def completelyMonotoneOnPositive (f : ℝ → ℝ) : Prop :=
  (∀ (k : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (iteratedDeriv k f) t) ∧
  (∀ (k : ℕ) (t : ℝ), 0 < t → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f t)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ f : ℝ → ℝ, completelyMonotoneOnPositive f ↔
    ∃ σ : Measure (Ioi (0 : ℝ)), ∀ t : ℝ, 0 < t →
      Integrable (fun s : Ioi (0 : ℝ) => Real.exp (-t * (s : ℝ))) σ ∧
      f t = ∫ s : Ioi (0 : ℝ), Real.exp (-t * (s : ℝ)) ∂σ

end Audit.A3235s41
