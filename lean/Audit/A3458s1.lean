import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s1

structure FusionData where
  Obj : Type
  FPdim : Obj → ℝ
  tensor : Obj → Obj → Obj
  dual : Obj → Obj
  unit : Obj
  Isomorphic : Obj → Obj → Prop

def claim_1 : Prop :=
  ∀ (C : FusionData) (V : C.Obj),
    C.FPdim V = 1 ↔ C.Isomorphic (C.tensor V (C.dual V)) C.unit

end Audit.A3458s1
