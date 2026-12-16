import Mathlib.Data.EReal.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s10

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L) (f : L → EReal),
    Function.Injective f → Monotone f → ∀ x y : L, x ≤ y →
    f x ≤ f y → f y ≤ f a → (¬ x ≤ a ∧ ¬ a ≤ x) → (¬ y ≤ a ∧ ¬ a ≤ y)

end Audit.A5169s10
