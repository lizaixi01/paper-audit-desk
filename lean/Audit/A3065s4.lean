import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s4

def claim_1 : Prop :=
  ∀ (X : Type) (r' r'' r''' r : Fin 3 → ℕ)
    (n' n'' n''' n : ℕ)
    (M : (Fin 3 → ℕ) → ℕ → Set X)
    (p₁ p₂ : X → X)
    (η : X → X)
    (Z : Set X)
    (F : Set X),
    (∀ x, x ∈ Z → p₁ x ∈ M r' n' ∧ p₂ x ∈ M r'' n'') →
    (∀ x, p₁ x ∈ M r' n' → p₂ x ∈ M r'' n'' → η x ∈ M r n) →
    (∀ x, η x ∈ M r n → p₂ x ∈ M r'' n'') →
    (∀ x, x ∈ Z → p₁ x ∈ M r' n' → p₂ x ∈ M r'' n'' → η x ∈ M r n) ∧
    (∀ x, η x ∈ M r n → p₁ x ∈ M r' n' ∧ p₂ x ∈ M r'' n'') ∧
    (∀ x, x ∈ F → p₁ x ∈ M r' n' → p₂ x ∈ M r'' n'' → η x ∈ M r n) ∧
    (∀ x, x ∈ F → p₁ x ∈ M r' n' → p₂ x ∈ M r'' n'' →
      p₂ (p₂ x) ∈ M r''' n''' → η x ∈ M r n)

end Audit.A3065s4
