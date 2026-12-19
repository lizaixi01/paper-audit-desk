import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463s1

structure Ops (L : Type) [CompleteLattice L] where
  m : L → L → L
  res : L → L → L
  ab : ∀ x y, m x y = m y x
  assoc : ∀ x y z, m (m x y) z = m x (m y z)
  one : ∀ x, m x ⊤ = x
  adj : ∀ x y z, m x y ≤ z ↔ x ≤ res y z

variable {L X Y : Type} [CompleteLattice L]

def enriched (o : Ops L) (d : X → X → L) :=
  (∀ x, d x x = ⊤) ∧ (∀ x y z, o.m (d x y) (d y z) ≤ d x z) ∧
  (∀ x y, d x y = ⊤ → d y x = ⊤ → x = y)

def hasSups (o : Ops L) (d : X → X → L) :=
  ∀ w : X → L, ∃ a, ∀ x, d a x = ⨅ y, o.res (w y) (d y x)

def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (o : Ops L) (X : Type) (d : X → X → L),
    enriched o d → ∀ c : X → X, (∀ x y, d x y ≤ d (c x) (c y)) →
    (∀ x, d x (c x) = ⊤) → (∀ x, c (c x)=c x) →
    (∀ x y, c y = y → d (c x) y = d x y) ∧
    (hasSups o d → hasSups o (fun a b : {u // c u = u} => d a.val b.val))

end Audit.A5463s1
