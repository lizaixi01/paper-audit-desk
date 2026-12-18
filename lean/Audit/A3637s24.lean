import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s24

abbrev Family (X : Type) := Set (Set X)

def uniformlyBounded {X : Type} [MetricSpace X] (U : Family X) : Prop :=
  ∃ B : ℝ, ∀ W ∈ U, ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ B

def splitOver {X : Type} [MetricSpace X] (r : ℝ) (A B : Family X) : Prop :=
  ∀ W ∈ A, ∃ C : Fin 2 → Family X,
    (∀ x, x ∈ W ↔ ∃ i, ∃ U ∈ C i, x ∈ U) ∧
    (∀ i, C i ⊆ B) ∧
    (∀ i, ∀ U ∈ C i, ∀ V ∈ C i, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y)

inductive Level {X : Type} [MetricSpace X] : Ordinal.{0} → Family X → Prop
  | bounded {A : Family X} : uniformlyBounded A → Level 0 A
  | split {A : Family X} {a : Ordinal.{0}} : 0 < a →
      ∀ (β : ℝ → Ordinal.{0}) (C : ℝ → Family X),
      (∀ r : ℝ, 0 < r → β r < a ∧ (C r).Countable ∧ splitOver r A (C r)) →
      (∀ r : ℝ, 0 < r → Level (β r) (C r)) → Level a A

def finiteAsymptoticDimension (X : Type) [MetricSpace X] : Prop :=
  ∃ n : ℕ, ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∃ U : Fin (n+1) → Family X,
    (∀ x, ∃ i, ∃ A ∈ U i, x ∈ A) ∧
    (∀ i, ∀ A ∈ U i, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ B) ∧
    (∀ i, ∀ A ∈ U i, ∀ C ∈ U i, A ≠ C → ∀ x ∈ A, ∀ y ∈ C, r ≤ dist x y)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (finiteAsymptoticDimension X → ∃ a : Ordinal.{0}, Level a {(Set.univ : Set X)}) ∧
    (finiteAsymptoticDimension X ↔ ∃ n : ℕ, Level n {(Set.univ : Set X)})

end Audit.A3637s24
