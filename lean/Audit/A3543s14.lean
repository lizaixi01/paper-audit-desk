import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s14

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
def semiperfect (A : Type) [Ring A] : Prop :=
  let J := Ring.jacobson A
  IsSemisimpleRing (A ⧸ J) ∧
    ∀ e : A ⧸ J, IsIdempotentElem e →
      ∃ a : A, IsIdempotentElem a ∧ Ideal.Quotient.mk J a = e

def idempotentIdeal {A : Type} [Ring A] (I : TwoSidedIdeal A) : Prop :=
  TwoSidedIdeal.span {z : A | ∃ x ∈ I, ∃ y ∈ I, x * y = z} = I

set_option maxHeartbeats 100000 in
def associatedIdeal {A : Type} [Ring A] (R : RecollementOf (RightModules A))
    (I : TwoSidedIdeal A) : Prop :=
  ∀ M : RightModules A,
    (∃ Y : R.left, Nonempty (R.inclusion.obj Y ≅ M)) ↔
      ∀ a ∈ I, ∀ m : M, (MulOpposite.op a) • m = 0

set_option maxHeartbeats 100000 in
def byModuleCategories {A : Type} [Ring A] (R : RecollementOf (RightModules A)) : Prop :=
  ∃ (B C : Type) (_ : Ring B) (_ : Ring C),
    Nonempty (R.left ≌ RightModules B) ∧ Nonempty (R.right ≌ RightModules C)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (A : Type) [Ring A], semiperfect A →
    ∀ R : RecollementOf (RightModules A),
      ∃ I : TwoSidedIdeal A,
        associatedIdeal R I ∧ idempotentIdeal I ∧
          (byModuleCategories R ↔
            ∃ e : A, IsIdempotentElem e ∧ I = TwoSidedIdeal.span {e})

end Audit.A3543s14
