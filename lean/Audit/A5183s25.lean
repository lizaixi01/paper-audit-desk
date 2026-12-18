import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183s25

abbrev Interval := ↥unitInterval

abbrev Operation := Interval → Interval → Interval

def twoUninorm (U : Operation) (e a f : Interval) : Prop :=
  e ≤ a ∧ a ≤ f ∧
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x, Monotone (U x)) ∧ (∀ y, Monotone (fun x => U x y)) ∧
  (∀ x, x ≤ a → U e x = x) ∧ (∀ x, a ≤ x → U f x = x)

noncomputable def exampleOperation (e a f x y : Interval) : Interval :=
  if (x ≤ e ∧ y ≤ e) ∨ ((a ≤ x ∧ x ≤ f) ∧ (a ≤ y ∧ y ≤ f)) then min x y
  else if (x ≤ a ∧ a ≤ y ∧ y ≤ f) ∨ ((a ≤ x ∧ x ≤ f) ∧ y ≤ a) then a
  else max x y

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (e a f : Interval), e ≤ a → a ≤ f →
    twoUninorm (exampleOperation e a f) e a f

end Audit.A5183s25
