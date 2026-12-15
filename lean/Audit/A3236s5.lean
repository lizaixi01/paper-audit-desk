import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s5

structure MonData where
  Obj : Type
  Hom : Obj → Obj → Type
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  idHom : ∀ A, Hom A A
  compHom : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C
  tensorHom : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  assocHom : ∀ A B C, Hom (tensorObj A (tensorObj B C)) (tensorObj (tensorObj A B) C)
  assocInv : ∀ A B C, Hom (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
  leftHom : ∀ A, Hom (tensorObj unitObj A) A
  leftInv : ∀ A, Hom A (tensorObj unitObj A)
  rightHom : ∀ A, Hom (tensorObj A unitObj) A
  rightInv : ∀ A, Hom A (tensorObj A unitObj)
  abelian : Prop
  complexLinear : Prop
def RigidWith (C : MonData) (M D : C.Obj) : Prop :=
  (∀ N : C.Obj, Nonempty (C.Hom (C.tensorObj N M) C.unitObj ≃ C.Hom N D)) ∧
  ∃ e : C.Hom (C.tensorObj D M) C.unitObj, ∃ i : C.Hom C.unitObj (C.tensorObj M D),
    C.compHom (C.compHom (C.compHom (C.compHom (C.leftInv M) (C.tensorHom i (C.idHom M))) (C.assocInv M D M)) (C.tensorHom (C.idHom M) e)) (C.rightHom M) = C.idHom M ∧
    C.compHom (C.compHom (C.compHom (C.compHom (C.rightInv D) (C.tensorHom (C.idHom D) i)) (C.assocHom D M D)) (C.tensorHom e (C.idHom D))) (C.leftHom D) = C.idHom D
def IsRigid (C : MonData) (M : C.Obj) : Prop :=
  ∃ D : C.Obj, RigidWith C M D
def claim_1 : Prop :=
  ∀ (C : MonData), C.abelian → C.complexLinear → ∀ (vee : C.Obj → C.Obj),
    (∀ M : C.Obj, IsRigid C M → RigidWith C M (vee M)) →
    ∀ M N : C.Obj, IsRigid C M → IsRigid C N →
      IsRigid C (C.tensorObj M N) ∧ vee (C.tensorObj M N) = C.tensorObj (vee N) (vee M)

end Audit.A3236s5
