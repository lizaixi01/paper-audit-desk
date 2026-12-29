import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s19

def claim_1 : Prop :=
  ∀ (τ s : ℝ) (a b : ℝ → ℝ),
    0 < τ →
    0 ≤ s →
    DifferentiableOn ℝ a (Set.Ici (0 : ℝ)) →
    DifferentiableOn ℝ b (Set.Ici (0 : ℝ)) →
    (∀ t : ℝ, 0 ≤ t → a t = b t) →
    (∀ t : ℝ, 0 ≤ t →
      τ * derivWithin a (Set.Ici (0 : ℝ)) t = b t * (s - a t * b t)) →
    (∀ t : ℝ, 0 ≤ t →
      τ * derivWithin b (Set.Ici (0 : ℝ)) t = a t * (s - a t * b t)) →
    ∀ t : ℝ, 0 ≤ t →
      τ * derivWithin (fun x : ℝ => a x * b x) (Set.Ici (0 : ℝ)) t =
        2 * (a t * b t) * (s - a t * b t)

end Audit.A10265s19
