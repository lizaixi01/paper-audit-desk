import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183s20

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
  ∀ (U V : Operation) (e a e' a' alpha : Interval),
    twoUninorm U e a ⊤ → twoUninorm V e' a' ⊤ →
    twoUninorm U e a ⊤ ∧ twoUninorm V e' a' ⊤ ∧
    (a < V alpha ⊤ → ∀ x, a ≤ x →
      U (V alpha e) x = U (V alpha e) a ∧
      U (V alpha e) a = U (V alpha ⊤) a ∧
      U (V alpha ⊤) a = a ∧ a = U a x)

end Audit.A5183s20
