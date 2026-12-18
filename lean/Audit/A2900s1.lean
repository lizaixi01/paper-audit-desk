import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2900s1

open Metric

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ n →
    ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ x y, dist (f x) (f y) ≤ K * dist x y + K) →
      (Continuous f ∧ ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S → IsCompact (f ⁻¹' S)) →
      ∀ y : EuclideanSpace ℝ (Fin n), infEDist y (Set.range f) ≤ ENNReal.ofReal C

end Audit.A2900s1
