import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463s10

structure Ops (L : Type) [CompleteLattice L] where
  m : L → L → L
  res : L → L → L
  ab : ∀ x y, m x y = m y x
  assoc : ∀ x y z, m (m x y) z = m x (m y z)
  one : ∀ x, m x ⊤ = x
  adj : ∀ x y z, m x y ≤ z ↔ x ≤ res y z

variable {L X Y : Type} [CompleteLattice L]

noncomputable def direct (o : Ops L) (p : X → Y → L) (u : X → L) (y : Y) :=
  ⨆ x, o.m (u x) (p x y)
noncomputable def right (o : Ops L) (p : X → Y → L) (v : Y → L) (x : X) :=
  ⨅ y, o.res (p x y) (v y)

def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (o : Ops L) (X Y : Type) (p : X → Y → L) (S : Set X),
    let q := fun i : S => p i.val
    let cls := fun u => right o p (direct o p u)
    let remove := ∀ u, ∃ a, direct o p u = direct o q a
    let reconstruct := ∀ u, direct o p u = direct o q (fun i => cls u i.val)
    let same := ∀ v, direct o p (right o p v) = direct o q (right o q v)
    let onto := ∀ w, cls w = w → ∃ a, right o q (direct o q a) = a ∧
      right o p (direct o q a) = w
    (remove ↔ reconstruct) ∧ (reconstruct ↔ same) ∧ (same ↔ onto)

end Audit.A5463s10
