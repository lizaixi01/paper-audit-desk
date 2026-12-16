import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5111s2

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
    ∀ (X : Set E) (f : E → E → ℝ), X.Nonempty → Convex ℝ X →
    (∀ y ∈ X, ∀ r : ℝ, Convex ℝ {x ∈ X | r ≤ f x y}) →
    (∀ x ∈ X, IsClosed {p : (↥(toWeakSpace ℝ E '' X)) × ℝ |
        f x ((toWeakSpace ℝ E).symm p.1.val) ≤ p.2}) →
    ∀ m : ℝ, IsLUB ((fun x => f x x) '' X) m →
    (∃ x₀ ∈ X, Bornology.IsBounded {y ∈ X | f x₀ y ≤ m}) →
    let V := fun y => ⨆ x : ↥X, (f x y : EReal)
    ∃ y ∈ X, IsLeast (V '' X) (V y) ∧ V y ≤ (m : EReal)

end Audit.A5111s2
