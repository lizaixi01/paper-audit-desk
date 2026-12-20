import Mathlib.Order.CompleteBooleanAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5570s61

-- In a Boolean frame, a / b = b \ a = a ⊔ bᶜ, and the involution is identity.
-- Keep all four dissimilarity laws (D1)–(D4) in addition to rigidity.
def rigid61 {B X : Type} [CompleteBooleanAlgebra B] (d : X → X → B) : Prop :=
  (∀ x, d x x = ⊥) ∧
  (∀ x y, d x x ⊔ d y y ≤ d x y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y, d x y = d x x ⊔ (d x x ⊔ (d x y)ᶜ)ᶜ) ∧
  (∀ x y z, d x z ≤ d x y ⊔ (d y y ⊔ (d y z)ᶜ)ᶜ)

-- Remark 3.14, sufficiency only. Symmetry is not an input here.
def claim_1 : Prop :=
  ∀ (B : Type) [CompleteBooleanAlgebra B] (X : Type) (d : X → X → B),
    (∀ x, d x x = ⊥) →
    (∀ x y z, d x z ≤ d x y ⊔ d y z) →
    rigid61 d

end Audit.A5570s61
