import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s8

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

def recollementEquiv {A : Type u} [Category.{v} A] [Abelian A]
    (R S : RecollementOf A) : Prop :=
  ∃ (F : A ≌ A) (G : R.right ≌ S.right),
    Nonempty (R.quotient ⋙ G.functor ≅ F.functor ⋙ S.quotient)

def TorsionPairIn {A : Type u} [Category.{v} A] [Abelian A]
    (T F : ObjectProperty A) : Prop :=
  (∀ (X Y : A), T X → F Y → ∀ α : X ⟶ Y, α = 0) ∧
  ∀ X : A, ∃ (U V : A) (f : U ⟶ X) (g : X ⟶ V) (z : f ≫ g = 0),
    T U ∧ F V ∧ (ShortComplex.mk f g z).ShortExact

def StrongHereditary {A : Type u} [Category.{v} A] [Abelian A]
    (T F : ObjectProperty A) : Prop :=
  ∃ (L : A ⥤ A) (η : 𝟭 A ⟶ L),
    ∀ X : A, T (kernel (η.app X)) ∧ T (cokernel (η.app X)) ∧ F (L.obj X) ∧
      ∀ S : ShortComplex A, S.ShortExact → T S.X₃ →
        ∀ f : S.X₁ ⟶ L.obj X, ∃ g : S.X₂ ⟶ L.obj X, S.f ≫ g = f

def StrongCohereditary {A : Type u} [Category.{v} A] [Abelian A]
    (T F : ObjectProperty A) : Prop :=
  ∃ (C : A ⥤ A) (ε : C ⟶ 𝟭 A),
    ∀ X : A, F (kernel (ε.app X)) ∧ F (cokernel (ε.app X)) ∧ T (C.obj X) ∧
      ∀ S : ShortComplex A, S.ShortExact → F S.X₁ →
        ∀ g : C.obj X ⟶ S.X₃, ∃ f : C.obj X ⟶ S.X₂, f ≫ S.g = g

def IsBilocalising {A : Type u} [Category.{v} A] [Abelian A]
    (P : ObjectProperty A) : Prop :=
  ∃ h : P.IsSerreClass,
    letI := h
    P.isoModSerre.Q.IsLeftAdjoint ∧ P.isoModSerre.Q.IsRightAdjoint

def StrongTriples (A : Type u) [Category.{v} A] [Abelian A] :=
  {triple : ObjectProperty A × ObjectProperty A × ObjectProperty A //
    TorsionPairIn triple.1 triple.2.1 ∧ TorsionPairIn triple.2.1 triple.2.2 ∧
    StrongCohereditary triple.1 triple.2.1 ∧ StrongHereditary triple.2.1 triple.2.2}

def claim_1 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A],
    let T := StrongTriples A
    let S := {P : ObjectProperty A // IsBilocalising P}
    let K := {P : ObjectProperty A // IsBilocalising P ∧
      ∃ (T F : ObjectProperty A), TorsionPairIn T P ∧ TorsionPairIn P F}
    Nonempty (Quot (@recollementEquiv A _ _) ≃ T) ∧ Nonempty (T ≃ K) ∧ Nonempty (K ≃ S)

end Audit.A3543s8
