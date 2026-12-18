import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183s43

abbrev Interval := ↥unitInterval

abbrev Operation := Interval → Interval → Interval

def twoUninorm (U : Operation) (e a f : Interval) : Prop :=
  e ≤ a ∧ a ≤ f ∧
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x, Monotone (U x)) ∧ (∀ y, Monotone (fun x => U x y)) ∧
  (∀ x, x ≤ a → U e x = x) ∧ (∀ x, a ≤ x → U f x = x)

def migrative (U V : Operation) (alpha : Interval) : Prop :=
  ∀ x y, U (V alpha x) y = U x (V alpha y)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (U V : Operation) (e a f e' a' f' alpha : Interval),
    twoUninorm U e a f → twoUninorm V e' a' f' →
    migrative U V alpha → a ≤ V alpha e →
    let B : Set Interval := {k | k < e ∧ V alpha k ≤ a}
    let eta := sSup B
    B.Nonempty → eta ∉ B →
      a < V alpha eta ∧
      (∀ x, eta ≤ x → V alpha eta ≤ V alpha x ∧ a < V alpha eta ∧
        V alpha x = U (V alpha f) x) ∧
      (∀ x, x < eta → V alpha x ≤ a ∧ V alpha x = U (V alpha e) x ∧
        U (V alpha f) x = U (V alpha e) x)

end Audit.A5183s43
