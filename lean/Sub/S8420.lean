import Mathlib
import Audit.A5301
import Audit.A5301s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8420

open Audit.A5301
open Audit.A5301s23 (fuzzy rightVal)

theorem curves (f : U → U) : ICond f ↔ fuzzy f := by
  rw [cond_eq]
  exact ⟨fun e => ⟨e ▸ ranti f,fun t => (congrFun e t).symm⟩,
    fun h => funext fun t => (h.2 t).symm⟩

def wrap (f : U → U) (p : fuzzy f) : Fuz := ⟨f,(curves f).mpr p⟩
theorem readBack (f : Fuz) : fuzzy f.val := (curves f.val).mp f.property

theorem joinExact (f g : Fuz) : JoinRel f g ↔
    Audit.A5301s23.liftedJoin f.val g.val=g.val := Iff.rfl

theorem solution : Audit.A5301.claim_23 ↔ Audit.A5301s23.claim_1 := by
  constructor
  · intro h f g a b
    exact (h (wrap f a) (wrap g b)).trans (joinExact _ _)
  intro h f g
  exact (h f.val g.val (readBack f) (readBack g)).trans (joinExact _ _).symm

end Sub.S8420
