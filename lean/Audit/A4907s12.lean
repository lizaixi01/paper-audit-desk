import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s12

def triOn {α : Type} [Lattice α] (e : α) (T : α → α → α) : Prop :=
  (∀ x ≤ e, ∀ y ≤ e, T x y ≤ e) ∧
  (∀ x ≤ e, ∀ y ≤ e, T x y = T y x) ∧
  (∀ x ≤ e, ∀ y ≤ e, ∀ z ≤ e, T (T x y) z = T x (T y z)) ∧
  (∀ x ≤ e, ∀ y ≤ e, ∀ z ≤ e, x ≤ y → T x z ≤ T y z) ∧
  (∀ x ≤ e, T e x = x)

noncomputable def combine {α : Type} [Lattice α] [BoundedOrder α]
    (e : α) (T : α → α → α) (i : α → α) (x y : α) : α := by
  classical
  let inc := fun a => ¬ a ≤ e ∧ ¬ e ≤ a
  exact if x ≤ e ∧ y ≤ e then T x y
    else if (e < x ∧ y ≤ e) ∨ (inc x ∧ y = e) then x
    else if (x ≤ e ∧ e < y) ∨ (x = e ∧ inc y) then y
    else if inc x ∧ y < e then i x ⊔ (x ⊓ e)
    else if x < e ∧ inc y then i y ⊔ (y ⊓ e)
    else ⊤

def claim_1 : Prop :=
  ∀ (α : Type) [Lattice α] [BoundedOrder α] (e : α), e ≠ ⊥ → e ≠ ⊤ →
    ∀ (T : α → α → α), triOn e T → ∀ i : α → α,
    (∀ x, i x ≤ x) → (∀ x y, i (x ⊓ y) = i x ⊓ i y) → (∀ x, i (i x) = i x) →
    let U := combine e T i
    ((∀ x y, U x y = U y x) ∧
     (∀ x y z, U (U x y) z = U x (U y z)) ∧
     (∀ x y z, x ≤ y → U x z ≤ U y z) ∧
     (∀ x, U e x = x)) ↔
    ∀ x, (¬ x ≤ e ∧ ¬ e ≤ x) → ¬ i x ≤ e

end Audit.A4907s12
