import Mathlib

set_option autoImplicit false

namespace Audit.A1704

/-- Theorem Gerzon bound -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Finset (EuclideanSpace ℝ (Fin n))) (α : ℝ),
    0 ≤ α → α < 1 →
    (∀ x ∈ X, ‖x‖ = 1) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → inner ℝ x y = α ∨ inner ℝ x y = -α) →
    X.card ≤ n * (n + 1) / 2

/-- Theorem s-distance harmonic bound -/
def claim_2 : Prop :=
  ∀ (n s : ℕ) (X : Finset (EuclideanSpace ℝ (Fin n))) (β : Fin s → ℝ),
    1 ≤ s → Function.Injective β →
    (∀ x ∈ X, ‖x‖ = 1) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i : Fin s, inner ℝ x y = β i) →
    (∀ i : Fin s, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ inner ℝ x y = β i) →
    X.card ≤ Nat.choose (n + s - 1) s + Nat.choose (n + s - 2) (s - 1)

end Audit.A1704
