import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s13

def borsukConjecture (d : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin d)),
    IsLUB {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, dist x y = r} 1 →
    ∃ P : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
      (⋃ i, P i) = S ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ i, ∃ δ : ℝ, δ < 1 ∧ ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ δ

def claim_1 : Prop :=
  ¬ borsukConjecture 1325 ∧ ∀ d : ℕ, 2014 < d → ¬ borsukConjecture d

end Audit.A2546s13
