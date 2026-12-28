import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s4

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, (X i).Nonempty) →
    (∀ i, IsClosed (X i)) →
    (∀ i, Convex ℝ (X i)) →
    ∀ (barx : EuclideanSpace ℝ (Fin n)) (δ : ℝ),
      0 < δ →
      (∀ z : EuclideanSpace ℝ (Fin n),
        ‖z - barx‖ ≤ δ → z ∈ ⋂ i : Fin m, X i) →
      ∀ (x : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ i, x i ∈ X i) →
        let hatx : EuclideanSpace ℝ (Fin n) :=
          (1 / (m : ℝ)) • (∑ i : Fin m, x i)
        let eps : ℝ := ∑ j : Fin m, Metric.infDist hatx (X j)
        let s : EuclideanSpace ℝ (Fin n) :=
          (eps / (eps + δ)) • barx + (δ / (eps + δ)) • hatx
        ‖hatx - s‖ ≤
          (1 / (δ * (m : ℝ))) * (∑ j : Fin m, ‖x j - barx‖) *
            (∑ j : Fin m, Metric.infDist hatx (X j))

end Audit.A3619s4
