import Mathlib
import Audit.A5075
import Audit.A5075s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8074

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

-- Compare at a fixed operation before changing the order of quantifiers.
-- The extra property can be arbitrary; idempotence is just one instance.
theorem atPoint (e : Pt) (U : Audit.A5075.Op) (P : Prop) :
    ((Uni U e ∧ P) ↔ boundary U e) ↔
    ((unitOp U e ∧ P) ↔
       ∃ g : Truth → Truth, Antitone g ∧ (∀ x y, g x = y ↔ g y = x) ∧ g e = e ∧
         (∀ x y, mixed e x y → rule34 U g x y) ∧
         ∀ x y, y = g x → x = g (g x) → U x y = U y x) :=
  iff_congr (and_congr bothUnit Iff.rfl) sameBoundary

theorem solution : Audit.A5075.claim_2 ↔ Audit.A5075s2.claim_1 := by
  unfold Audit.A5075.claim_2 Audit.A5075s2.claim_1
  apply forall_congr'
  intro e
  rw [forall_comm]
  apply forall_congr'
  intro U
  rw [Audit.A5075.inner,and_imp]
  exact imp_congr Iff.rfl (imp_congr Iff.rfl (atPoint e U (idemp U)))

end Sub.S8074
