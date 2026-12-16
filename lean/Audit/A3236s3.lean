import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s3

structure MyCat where
  Obj : Type
  Hom : Obj → Obj → Type
  idHom : ∀ X, Hom X X
  compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X Y X2 Y2}, Hom X Y → Hom X2 Y2 → Hom (tensorObj X X2) (tensorObj Y Y2)
  unitObj : Obj
  assocHom : ∀ L M N, Hom (tensorObj L (tensorObj M N)) (tensorObj (tensorObj L M) N)
  assocInv : ∀ L M N, Hom (tensorObj (tensorObj L M) N) (tensorObj L (tensorObj M N))
  leftHom : ∀ M, Hom (tensorObj unitObj M) M
  leftInv : ∀ M, Hom M (tensorObj unitObj M)
  rightHom : ∀ M, Hom (tensorObj M unitObj) M
  rightInv : ∀ M, Hom M (tensorObj M unitObj)
  abelianProp : Prop
  complexLinearProp : Prop
def IsEpi {S : MyCat} {X Y : S.Obj} (f : S.Hom X Y) : Prop :=
  ∀ Z (g h : S.Hom Y Z), S.compHom f g = S.compHom f h → g = h
def IsMono {S : MyCat} {X Y : S.Obj} (f : S.Hom X Y) : Prop :=
  ∀ Z (g h : S.Hom Z X), S.compHom g f = S.compHom h f → g = h
def IsProjectiveObj (S : MyCat) (P : S.Obj) : Prop :=
  ∀ {X Y : S.Obj} (f : S.Hom X Y), IsEpi f → ∀ g : S.Hom P Y, ∃ h : S.Hom P X, S.compHom h f = g
def IsInjectiveObj (S : MyCat) (I : S.Obj) : Prop :=
  ∀ {X Y : S.Obj} (f : S.Hom X Y), IsMono f → ∀ g : S.Hom X I, ∃ h : S.Hom Y I, S.compHom f h = g
def IsRigidWithDual (S : MyCat) (M Md : S.Obj) : Prop :=
  (∀ N : S.Obj, Nonempty ((S.Hom (S.tensorObj N M) S.unitObj) ≃ (S.Hom N Md))) ∧
  ∃ e : S.Hom (S.tensorObj Md M) S.unitObj, ∃ i : S.Hom S.unitObj (S.tensorObj M Md),
    S.idHom M = S.compHom (S.compHom (S.compHom (S.compHom (S.leftInv M) (S.tensorHom i (S.idHom M))) (S.assocInv M Md M)) (S.tensorHom (S.idHom M) e)) (S.rightHom M) ∧
    S.idHom Md = S.compHom (S.compHom (S.compHom (S.compHom (S.rightInv Md) (S.tensorHom (S.idHom Md) i)) (S.assocHom Md M Md)) (S.tensorHom e (S.idHom Md))) (S.leftHom Md)
def claim_1 : Prop :=
  ∀ (S : MyCat) (M Md : S.Obj), S.abelianProp → S.complexLinearProp → IsRigidWithDual S M Md →
    (∀ P : S.Obj, IsProjectiveObj S P → IsProjectiveObj S (S.tensorObj Md P)) ∧
    (∀ I : S.Obj, IsInjectiveObj S I → ∀ Md2 : S.Obj, IsRigidWithDual S Md Md2 → IsInjectiveObj S (S.tensorObj M I))

end Audit.A3236s3
