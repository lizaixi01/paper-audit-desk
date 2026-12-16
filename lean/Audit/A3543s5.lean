import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s5

universe u

open CategoryTheory Limits

def IsTorsionPair {A : Type u} [Category.{u} A] [Abelian A]
    (X Y : Set A) : Prop :=
  (∀ ⦃x y : A⦄, x ∈ X → y ∈ Y → ∀ f : x ⟶ y, f = 0) ∧
  ∀ a : A, ∃ x ∈ X, ∃ y ∈ Y, ∃ (i : x ⟶ a) (p : a ⟶ y)
      (h : i ≫ p = 0),
    Mono i ∧ Epi p ∧ (ShortComplex.mk i p h).Exact

def IsTTFTriple {A : Type u} [Category.{u} A] [Abelian A]
    (X Y Z : Set A) : Prop :=
  IsTorsionPair X Y ∧ IsTorsionPair Y Z

def PreservesProducts {A : Type u} [Category.{u} A]
    (F : A ⥤ A) : Prop :=
  ∀ (ι : Type u) (G : Discrete ι ⥤ A)
    [HasLimit G], PreservesLimit G F

def PreservesCoproducts {A : Type u} [Category.{u} A]
    (F : A ⥤ A) : Prop :=
  ∀ (ι : Type u) (G : Discrete ι ⥤ A)
    [HasColimit G], PreservesColimit G F

def IsLeftExact {A : Type u} [Category.{u} A] (F : A ⥤ A) : Prop :=
  PreservesFiniteLimits F

def IsRightExact {A : Type u} [Category.{u} A] (F : A ⥤ A) : Prop :=
  PreservesFiniteColimits F

def IsRadicalFunctor {A : Type u} [Category.{u} A] [Abelian A]
    (F : A ⥤ A) : Prop :=
  ∃ μ : F ⟶ 𝟭 A, (∀ a : A, Mono (μ.app a)) ∧
    ∀ a : A, IsZero (F.obj (cokernel (μ.app a)))

def IsCoradicalFunctor {A : Type u} [Category.{u} A] [Abelian A]
    (G : A ⥤ A) : Prop :=
  ∃ ν : 𝟭 A ⟶ G, (∀ a : A, Epi (ν.app a)) ∧
    ∀ a : A, IsZero (G.obj (kernel (ν.app a)))

def TTFTriples (A : Type u) [Category.{u} A] [Abelian A] : Type u :=
  { p : Set A × Set A × Set A // IsTTFTriple p.1 p.2.1 p.2.2 }

def LeftExactRadicalFunctorsPreservingProducts
    (A : Type u) [Category.{u} A] [Abelian A] : Type u :=
  { F : A ⥤ A // IsLeftExact F ∧ PreservesProducts F ∧ IsRadicalFunctor F }

def RightExactCoradicalFunctorsPreservingCoproducts
    (A : Type u) [Category.{u} A] [Abelian A] : Type u :=
  { G : A ⥤ A // IsRightExact G ∧ PreservesCoproducts G ∧ IsCoradicalFunctor G }

def claim_1 : Prop :=
  ∀ (A : Type u) [Category.{u} A] [Abelian A] [WellPowered A]
    [HasLimits A] [HasColimits A],
    Nonempty (TTFTriples A ≃ LeftExactRadicalFunctorsPreservingProducts A) ∧
    Nonempty (TTFTriples A ≃ RightExactCoradicalFunctorsPreservingCoproducts A) ∧
    Nonempty (LeftExactRadicalFunctorsPreservingProducts A ≃
      RightExactCoradicalFunctorsPreservingCoproducts A)

end Audit.A3543s5
