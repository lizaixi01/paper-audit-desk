import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s8

structure AbelianCategory where
  Obj : Type
  isAbelian : Prop

structure Recollement (A : AbelianCategory) where
  B : Type
  C : Type
  iStar : B → A.Obj
  iDoubleStar : A.Obj → B
  iBang : A.Obj → B
  jBang : A.Obj → C
  jStar : A.Obj → C
  jDoubleStar : C → A.Obj
  adjointTriples : Prop
  fullyFaithful : Prop
  imageIsKernel : Prop

structure RecollementClass (A : AbelianCategory) where
  representative : Recollement A
  equivalent : Prop

structure TorsionPair (A : AbelianCategory) where
  X : A.Obj → Prop
  Y : A.Obj → Prop
  orthogonal : Prop
  decomposition : Prop

structure StrongTTFTripleClass (A : AbelianCategory) where
  X : A.Obj → Prop
  Y : A.Obj → Prop
  Z : A.Obj → Prop
  firstTorsionPair : TorsionPair A
  secondTorsionPair : TorsionPair A
  strong : Prop

structure TTFClassClass (A : AbelianCategory) where
  Y : A.Obj → Prop
  firstTorsionPair : TorsionPair A
  secondTorsionPair : TorsionPair A
  bilocalising : Prop

structure SerreSubcategoryClass (A : AbelianCategory) where
  Y : A.Obj → Prop
  serre : Prop
  bilocalising : Prop

def RecollementClasses (A : AbelianCategory) : Set (RecollementClass A) :=
  Set.univ

def StrongTTFTripleClasses (A : AbelianCategory) : Set (StrongTTFTripleClass A) :=
  Set.univ

def TTFClassClasses (A : AbelianCategory) : Set (TTFClassClass A) :=
  Set.univ

def SerreSubcategoryClasses (A : AbelianCategory) : Set (SerreSubcategoryClass A) :=
  Set.univ

def claim_1 : Prop :=
  ∀ A : AbelianCategory,
    Nonempty (RecollementClasses A ≃ StrongTTFTripleClasses A) ∧
      Nonempty (RecollementClasses A ≃ TTFClassClasses A) ∧
      Nonempty (RecollementClasses A ≃ SerreSubcategoryClasses A)

end Audit.A3543s8
