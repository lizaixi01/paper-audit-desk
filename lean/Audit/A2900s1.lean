import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2900s1

def CoarselyLipschitzProper {n : ℕ}
    (K : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x y, dist (f x) (f y) ≤ K * dist x y + K) ∧ IsProperMap f

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ K : ℝ, ∃ C : ℝ,
    ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      CoarselyLipschitzProper K f →
        Metric.hausdorffDist (Set.range f) Set.univ ≤ C

end Audit.A2900s1
