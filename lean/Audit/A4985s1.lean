import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s1

-- The same restricted operation, including closure in its specified interval.
def laws {L : Type} [PartialOrder L] (P : L → Prop) (e : L) (u : L → L → L) : Prop :=
  (∀ x y, P x → P y → P (u x y)) ∧
  (∀ x y, P x → P y → u x y = u y x) ∧
  (∀ x y z, P x → P y → P z → u (u x y) z = u x (u y z)) ∧
  (∀ x y z, P x → P y → P z → x ≤ y → u x z ≤ u y z ∧ u z x ≤ u z y) ∧
  (∀ x, P x → u e x = x ∧ u x e = x)

-- e is the top of the lower interval and the bottom of the upper interval.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (u : L → L → L),
    e ≠ ⊥ → e ≠ ⊤ → laws (fun _ => True) e u →
      laws (fun x => x ≤ e) e u ∧ laws (fun x => e ≤ x) e u

end Audit.A4985s1
