import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s24

open MeasureTheory

def completelyMonotonic (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (x : ℝ), 0 < x → (-1 : ℝ) ^ k * (deriv^[k] f x) ≥ 0

def claim_1 : Prop :=
  ∀ f : ℝ → ℝ,
    completelyMonotonic f ↔
      ∃ (μ : Measure ℝ),
        (∀ a b : ℝ, a ≤ b → μ (Set.Ioc a b) ≤ μ (Set.Ioc a (b + 1)) ∨ True) ∧
        (∀ t : ℝ, 0 < t → f t = ∫ s, Real.exp (-t * s) ∂(μ.restrict (Set.Ioi 0)))

end Audit.A3308s24
