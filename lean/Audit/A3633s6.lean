import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s6

open MeasureTheory Real

noncomputable def expv (ν : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ := ∫ p, f p ∂ν

noncomputable def claim_1 : Prop :=
  ∀ (ν : Measure (ℝ × ℝ)) (τ : ℝ),
    IsProbabilityMeasure ν →
    0 < τ →
    τ ≤ 1 / 3 →
    (∀ t : ℝ, ∫ p, Real.exp (t * p.2) ∂ν ≤ Real.exp (t ^ 2 * τ ^ 2 / 2)) →
    expv ν (fun p => p.1 * Real.exp p.2)
        ≤ expv ν (fun p => p.1)
            + Real.sqrt (expv ν (fun p => p.1 ^ 2)) * (τ + 3 * τ ^ 2)
      ∧ expv ν (fun p => p.1)
            + Real.sqrt (expv ν (fun p => p.1 ^ 2)) * (τ + 3 * τ ^ 2)
          ≤ expv ν (fun p => p.1)
              + (Real.sqrt (expv ν (fun p => (p.1 - expv ν (fun q => q.1)) ^ 2))
                  + expv ν (fun p => p.1)) * (τ + 3 * τ ^ 2)

end Audit.A3633s6
