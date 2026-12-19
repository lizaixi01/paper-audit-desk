import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463s25

def common {X Y : Type} (R : X → Y → Prop) (A : Set X) : Set Y :=
  { y | ∀ x ∈ A, R x y }

def claim_1 : Prop := ∀ (X Y : Type) (R : X → Y → Prop) (keep : Set X),
  (∀ A : Set X, ∃ B : Set X, B ⊆ keep ∧ common R A = common R B) ↔
  (∀ x ∉ keep, ∃ U : Set X, x ∉ U ∧ common R {x} = common R U)

end Audit.A5463s25
