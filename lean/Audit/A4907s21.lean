import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s21

def isUninormAt {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U x (U y z) = U (U x y) z) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z, x ≤ y → U z x ≤ U z y) ∧
  (∀ x, U e x = x)

-- Remark 2.1. In a bounded lattice the conditions y ∉ [0,e] and
-- y ∉ [e,1] amount to ¬ y ≤ e and ¬ e ≤ y, respectively.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), e ≠ ⊥ → e ≠ ⊤ →
    let Umax : Set (L → L → L) :=
      {U | isUninormAt e U ∧ ∀ x y, x < e → ¬ y ≤ e → U x y = y}
    let Umin : Set (L → L → L) :=
      {U | isUninormAt e U ∧ ∀ x y, e < x → ¬ e ≤ y → U x y = y}
    let UrMax : Set (L → L → L) :=
      {U | isUninormAt e U ∧ ∀ x y, x < e → ¬ y ≤ e → U x y = x}
    let UrMin : Set (L → L → L) :=
      {U | isUninormAt e U ∧ ∀ x y, e < x → ¬ e ≤ y → U x y = x}
    let UstarMax : Set (L → L → L) :=
      {U | isUninormAt e U ∧ ∀ x y, x < e → e < y → U x y = y}
    let UstarMin : Set (L → L → L) :=
      {U | isUninormAt e U ∧ ∀ x y, e < x → y < e → U x y = y}
    (Umax ∪ UrMin ⊆ UstarMax) ∧ (Umin ∪ UrMax ⊆ UstarMin)

end Audit.A4907s21
