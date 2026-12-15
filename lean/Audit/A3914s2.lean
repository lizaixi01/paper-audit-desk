import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s2

def claim_1 : Prop :=
  ∀ {α : Type*} [Fintype α] (add : α → α → α) (zero : α),
    (∀ x y : α, add x y = add y x) →
    (∀ x y z : α, add (add x y) z = add x (add y z)) →
    (∀ x : α, add zero x = x) →
    (∀ x : α, add x zero = x) →
    (∀ x : α, add x x = zero) →
    ∃ k : ℕ, Fintype.card α = 2 ^ k

end Audit.A3914s2
