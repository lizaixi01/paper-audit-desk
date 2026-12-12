import Mathlib

set_option autoImplicit false

namespace Audit.A2546s1

def claim_1 : Prop :=
  ∀ d : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin d)), Metric.diam S = 1 →
    ∃ P : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, IsClosed (P i)) ∧
      (∀ i, P i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = S ∧
      (∀ i, Metric.diam (P i) < 1)

end Audit.A2546s1
