import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s3

universe u v

structure MonoidalCategory where
  Object : Type u
  Hom : Object → Object → Type v
  id : (X : Object) → Hom X X
  comp : {X Y Z : Object} → Hom X Y → Hom Y Z → Hom X Z
  tensor : Object → Object → Object
  tensorHom : {X Y Z T : Object} →
    Hom X Y → Hom Z T → Hom (tensor X Z) (tensor Y T)
  unit : Object
  associator : (X Y Z : Object) →
    Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  leftUnitor : (X : Object) → Hom (tensor unit X) X
  rightUnitor : (X : Object) → Hom (tensor X unit) X
  associativityLaw : Prop
  pentagonLaw : Prop
  triangleLaw : Prop
  leftUnitorLaw : Prop
  rightUnitorLaw : Prop
  epi : {X Y : Object} → Hom X Y → Prop
  mono : {X Y : Object} → Hom X Y → Prop
  cLinear : Prop
  abelian : Prop
  dual : Object → Object
  evaluation : (X : Object) → Hom (tensor (dual X) X) unit
  coevaluation : (X : Object) → Hom unit (tensor X (dual X))
  rigidLaw : (X : Object) → Prop

def Rigid (C : MonoidalCategory.{u, v}) (X : C.Object) : Prop :=
  C.rigidLaw X

def Projective (C : MonoidalCategory.{u, v}) (P : C.Object) : Prop :=
  ∀ (A B : C.Object) (f : C.Hom A B), C.epi f →
    ∀ (g : C.Hom A P), ∃ (h : C.Hom B P), C.comp f h = g

def Injective (C : MonoidalCategory.{u, v}) (I : C.Object) : Prop :=
  ∀ (A B : C.Object) (f : C.Hom A B), C.mono f →
    ∀ (g : C.Hom I B), ∃ (h : C.Hom I A), C.comp h f = g

def claim_1 : Prop :=
  ∀ (C : MonoidalCategory.{u, v}), C.cLinear ∧ C.abelian →
    ∀ (M : C.Object), Rigid C M →
      ∀ (P : C.Object), Projective C P →
        Projective C (C.tensor (C.dual M) P) ∧
      ∀ (I : C.Object), Injective C I →
        Rigid C (C.dual M) →
          Injective C (C.tensor M I)

end Audit.A3236s3
