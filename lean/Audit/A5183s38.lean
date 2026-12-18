import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183s38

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
  ∀ (U V : Operation) (e a f e' a' f' alpha : Interval),
    twoUninorm U e a f → twoUninorm V e' a' f' →
    a' ≤ f → f ≤ V alpha f → f' ≤ alpha → a' ≤ e →
      V alpha e ≤ V f' e ∧ V f' e = e

end Audit.A5183s38
