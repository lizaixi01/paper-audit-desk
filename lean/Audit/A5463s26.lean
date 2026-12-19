import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463s26

def objects {X Y : Type} (R : X → Y → Prop) (B : Set Y) : Set X :=
  { x | ∀ y ∈ B, R x y }

def claim_1 : Prop := ∀ (X Y : Type) (R : X → Y → Prop) (keep : Set Y),
  (∀ B : Set Y, ∃ C : Set Y, C ⊆ keep ∧ objects R B = objects R C) ↔
  (∀ y ∉ keep, ∃ V : Set Y, y ∉ V ∧ objects R {y} = objects R V)

end Audit.A5463s26
