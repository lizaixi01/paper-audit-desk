import Mathlib
import Audit.A5075
import Audit.A5075s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7868

open Audit.A5075
open Audit.A5075s25 hiding Op
open Set
variable {F U : Audit.A5075.Op} {a b k e : Pt}

theorem bothInc : inc2 F ↔ orderPreserving F := by
  constructor
  · intro p
    exact ⟨fun _ _ _ h => p le_rfl h, fun _ _ _ h => p h le_rfl⟩
  rintro ⟨p,q⟩ x y z w i j
  exact (q z i).trans (p y j)

theorem bothUnit : Uni U e ↔ unitOp U e := by
  constructor
  · intro p
    exact ⟨bothInc.mp p.inc,p.comm,p.assoc,p.unit⟩
  rintro ⟨inc,c,d,u⟩
  exact ⟨⟨c,d,bothInc.mpr inc⟩,u⟩

theorem samePair : (U = lower e ∨ U = upper e) ↔
    (∀ x y, U x y = if e ≤ x ∧ e ≤ y then max x y else min x y) ∨
    (∀ x y, U x y = if x ≤ e ∧ y ≤ e then min x y else max x y) := by
  simp only [funext_iff,lower,upper,minSide,maxSide]

theorem solution : Audit.A5075.claim_25 ↔ Audit.A5075s25.claim_1 := by
  constructor
  · intro h e U l u p i
    exact samePair.mp (h e U ⟨l,u⟩ (bothUnit.mpr p) i)
  intro h e U ie p i
  exact samePair.mpr (h e U ie.1 ie.2 (bothUnit.mp p) i)

end Sub.S7868
