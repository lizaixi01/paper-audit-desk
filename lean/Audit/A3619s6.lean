import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s6

def claim_1 : Prop :=
  ∀ (n : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (u : ℕ → EuclideanSpace ℝ (Fin n)) (tilde_y : EuclideanSpace ℝ (Fin n)),
    Y.Nonempty →
    IsClosed Y →
    Convex ℝ Y →
    Filter.Tendsto u Filter.atTop (nhds tilde_y) →
    tilde_y ∈ Y →
    (∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)), y ∈ Y →
      ‖u (k + 1) - y‖ ≤ ‖u k - y‖) →
    ∀ k : ℕ, ‖u k - tilde_y‖ ≤ 2 * Metric.infDist (u k) Y

end Audit.A3619s6
