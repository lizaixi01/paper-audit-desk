import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s12

def claim_1 : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
      (A : Finset α) (B : Finset β)
      (r : α → β → Prop) [DecidableRel r] (X : ℝ),
      (B.card : ℝ) ≤ X →
      c₁ * X ≤ (((A ×ˢ B).filter (fun p => r p.1 p.2)).card : ℝ) →
      c₂ * X ^ 2 / (B.card : ℝ) ≤
        ((((A ×ˢ A) ×ˢ B).filter
          (fun p => p.1.1 ≠ p.1.2 ∧ r p.1.1 p.2 ∧ r p.1.2 p.2)).card : ℝ)

end Audit.A3749s12
