import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s6

open CategoryTheory CategoryTheory.Limits

universe u v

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

def claim_1 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A]
    (X Y Z : ObjectProperty A), TorsionPairIn X Y → TorsionPairIn Y Z →
    ∃ h : Y.IsSerreClass,
      letI := h
      (Y.isoModSerre.Q.IsLeftAdjoint ↔ StrongHereditary Y Z) ∧
        (Y.isoModSerre.Q.IsRightAdjoint ↔ StrongCohereditary X Y)

end Audit.A3543s6
