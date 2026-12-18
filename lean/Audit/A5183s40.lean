import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183s40

abbrev Interval := ↥unitInterval

abbrev Operation := Interval → Interval → Interval

def twoUninorm (U : Operation) (e a f : Interval) : Prop :=
  e ≤ a ∧ a ≤ f ∧
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x, Monotone (U x)) ∧ (∀ y, Monotone (fun x => U x y)) ∧
  (∀ x, x ≤ a → U e x = x) ∧ (∀ x, a ≤ x → U f x = x)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (U V : Operation) (a b alpha : Interval),
    twoUninorm U ⊥ a ⊤ → twoUninorm V ⊥ b ⊤ →
    (b < a → alpha < a → V alpha ⊥ < a ∧ V alpha ⊥ ≠ U (V alpha ⊥) ⊥) ∧
    (a < b → a < alpha → V alpha ⊥ = a)

end Audit.A5183s40
