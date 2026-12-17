import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s13

open CategoryTheory CategoryTheory.Limits

universe u v

structure RecollementOf (A : Type u) [Category.{v} A] [Abelian A] where
  left : Cat.{v, u}
  right : Cat.{v, u}
  leftAbelian : Abelian left
  rightAbelian : Abelian right
  inclusion : left ⥤ A
  iStar : A ⥤ left
  iShriek : A ⥤ left
  quotient : A ⥤ right
  jShriek : right ⥤ A
  jStar : right ⥤ A
  additive :
    inclusion.Additive ∧ iStar.Additive ∧ iShriek.Additive ∧
    quotient.Additive ∧ jShriek.Additive ∧ jStar.Additive
  iLeft : iStar ⊣ inclusion
  iRight : inclusion ⊣ iShriek
  jLeft : jShriek ⊣ quotient
  jRight : quotient ⊣ jStar
  iFull : inclusion.Full
  iFaithful : inclusion.Faithful
  jShriekFull : jShriek.Full
  jShriekFaithful : jShriek.Faithful
  jStarFull : jStar.Full
  jStarFaithful : jStar.Faithful
  image_eq_kernel : ∀ X : A, (∃ Y : left, Nonempty (inclusion.obj Y ≅ X)) ↔ IsZero (quotient.obj X)

abbrev RightModules (A : Type) [Ring A] := ModuleCat.{0} (MulOpposite A)

set_option maxHeartbeats 100000 in
def byModuleCategories {A : Type} [Ring A] (R : RecollementOf (RightModules A)) : Prop :=
  ∃ (B C : Type) (_ : Ring B) (_ : Ring C),
    Nonempty (R.left ≌ RightModules B) ∧ Nonempty (R.right ≌ RightModules C)

def principalRightModule {A : Type} [Ring A] (e : A) : Submodule (MulOpposite A) A :=
  LinearMap.range (RingEquiv.moduleEndSelfOp (R := A) e)

abbrev cornerEndRing {A : Type} [Ring A] (e : A) :=
  Module.End (MulOpposite A) (principalRightModule e)

set_option maxHeartbeats 100000 in
def homRightModule {R : Type} [Ring R] (M N : Type)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Module (MulOpposite (Module.End R M)) (M →ₗ[R] N) where
  smul f g := g.comp f.unop
  one_smul g := LinearMap.comp_id g
  mul_smul _ _ _ := rfl
  smul_zero f := LinearMap.zero_comp f.unop
  smul_add f g h := LinearMap.add_comp f.unop h g
  add_smul f g h := LinearMap.comp_add f.unop g.unop h
  zero_smul g := LinearMap.comp_zero g

set_option maxHeartbeats 100000 in
def cornerHomObj {A : Type} [Ring A] (e : A) (X : RightModules A) :
    RightModules (cornerEndRing e) :=
  letI := homRightModule (R := MulOpposite A) (principalRightModule e) X
  ModuleCat.of (MulOpposite (cornerEndRing e)) (principalRightModule e →ₗ[MulOpposite A] X)

set_option maxHeartbeats 100000 in
def cornerHom {A : Type} [Ring A] (e : A) : RightModules A ⥤ RightModules (cornerEndRing e) where
  obj := cornerHomObj e
  map {X Y} f := ModuleCat.ofHom (X := cornerHomObj e X) (Y := cornerHomObj e Y)
    { toFun g := f.hom.comp g
      map_add' g h := LinearMap.comp_add g h f.hom
      map_smul' _ _ := rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun g => LinearMap.id_comp g)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

noncomputable def quotientInclusion {A : Type} [Ring A] (I : TwoSidedIdeal A) :
    RightModules I.ringCon.Quotient ⥤ RightModules A :=
  ModuleCat.restrictScalars I.ringCon.mk'.op

set_option maxHeartbeats 100000 in
def inducedUpToEquivalence {A : Type} [Ring A] (R : RecollementOf (RightModules A)) : Prop :=
  ∃ (S : Type) (_ : Ring S) (e : S), IsIdempotentElem e ∧
    let I : TwoSidedIdeal S := TwoSidedIdeal.span {e}
    ∃ (F : RightModules A ≌ RightModules S)
      (L : R.left ≌ RightModules I.ringCon.Quotient)
      (G : R.right ≌ RightModules (cornerEndRing e)),
      Nonempty (R.inclusion ⋙ F.functor ≅ L.functor ⋙ quotientInclusion I) ∧
      Nonempty (R.quotient ⋙ G.functor ≅ F.functor ⋙ cornerHom e)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (R : RecollementOf (RightModules A)),
    byModuleCategories R ↔ inducedUpToEquivalence R

end Audit.A3543s13
