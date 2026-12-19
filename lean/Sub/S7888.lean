import Mathlib
import Audit.A5075
import Audit.A5075s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7888

open Audit.A5075
open Audit.A5075s2 hiding Op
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

theorem sameDiag (g : Fz) : diagonal g ↔ ∀ x y, g x = y ↔ g y = x := by
  exact ⟨fun p x y => ⟨fun h => ((p x y).mp h.symm).symm,
    fun h => ((p x y).mpr h.symm).symm⟩,
    fun p x y => ⟨fun h => ((p x y).mp h.symm).symm,
      fun h => ((p x y).mpr h.symm).symm⟩⟩

theorem sameBoundary : boundary U e ↔
    ∃ g : Truth → Truth, Antitone g ∧ (∀ x y, g x = y ↔ g y = x) ∧ g e = e ∧
      (∀ x y, mixed e x y → rule34 U g x y) ∧
      ∀ x y, y = g x → x = g (g x) → U x y = U y x := by
  unfold boundary
  exact exists_congr fun g => and_congr Iff.rfl (and_congr (sameDiag g) Iff.rfl)

theorem solution : Audit.A5075.claim_2 ↔ Audit.A5075s2.claim_1 := by
  constructor
  · intro h e U l u
    exact (and_congr bothUnit.symm Iff.rfl).trans ((h e ⟨l,u⟩ U).trans sameBoundary)
  intro h e ie U
  exact (and_congr bothUnit Iff.rfl).trans ((h e U ie.1 ie.2).trans sameBoundary.symm)

end Sub.S7888
