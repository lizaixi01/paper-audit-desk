import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s1

open Classical

noncomputable def euclideanProjection {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : ∃ p ∈ X, ∀ q ∈ X, ‖x - p‖ ≤ ‖x - q‖ then
    Classical.choose h
  else
    x

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    X.Nonempty → IsClosed X → Convex ℝ X →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        y ∈ X →
          inner ℝ (euclideanProjection X x - x) (x - y) ≤
            - (‖euclideanProjection X x - x‖ ^ 2)

end Audit.A3619s1
