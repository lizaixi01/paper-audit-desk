import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s7

universe u v

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor

def FunctorAdd {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    [Preadditive X] [Preadditive Y] (F : X ⥤ Y) : Prop :=
  ∀ {A B : X} (f g : A ⟶ B), F.map (f + g) = F.map f + F.map g

def FunctorFullyFaithful {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    (F : X ⥤ Y) : Prop :=
  ∀ (A B : X), Function.Bijective (fun f : A ⟶ B => F.map f)

def FunctorEquiv {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    (F : X ⥤ Y) : Prop :=
  ∃ (G : Y ⥤ X),
    Nonempty (F.comp G ≅ Functor.id X) ∧
    Nonempty (G.comp F ≅ Functor.id Y)

def FunctorExact {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    [Abelian X] [Abelian Y] (F : X ⥤ Y) : Prop :=
  FunctorAdd F ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F

def ExactEquivalence {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    [Abelian X] [Abelian Y] (F : X ⥤ Y) : Prop :=
  FunctorEquiv F ∧ FunctorExact F

def EssentialImageObj {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    (F : X ⥤ Y) (Y0 : Y) : Prop :=
  ∃ X0 : X, Nonempty (Iso (F.obj X0) Y0)

def KernelObject {X Y : Type u} [Category.{v} X] [Category.{v} Y]
    (F : X ⥤ Y) (X0 : X) : Prop :=
  IsZero (F.obj X0)

def ImageKernelEq {B A C : Type u}
    [Category.{v} B] [Category.{v} A] [Category.{v} C]
    (i : B ⥤ A) (j : A ⥤ C) : Prop :=
  ∀ X : A, EssentialImageObj i X ↔ KernelObject j X

structure Recollement (B A C : Type u)
    [Category.{v} B] [Category.{v} A] [Category.{v} C]
    [Abelian B] [Abelian A] [Abelian C] where
  istar_sub : B ⥤ A
  istar_sup : A ⥤ B
  istar_bang : A ⥤ B
  jstar_bang : C ⥤ A
  jstar_sup : A ⥤ C
  jstar_sub : C ⥤ A
  add_istar_sub : FunctorAdd istar_sub
  add_istar_sup : FunctorAdd istar_sup
  add_istar_bang : FunctorAdd istar_bang
  add_jstar_bang : FunctorAdd jstar_bang
  add_jstar_sup : FunctorAdd jstar_sup
  add_jstar_sub : FunctorAdd jstar_sub
  adj_istar : Adjunction istar_sup istar_sub
  adj_istar_bang : Adjunction istar_sub istar_bang
  adj_jstar_bang : Adjunction jstar_bang jstar_sup
  adj_jstar_sub : Adjunction jstar_sup jstar_sub
  ff_istar_sub : FunctorFullyFaithful istar_sub
  ff_jstar_bang : FunctorFullyFaithful jstar_bang
  ff_jstar_sub : FunctorFullyFaithful jstar_sub
  image_kernel : ImageKernelEq istar_sub jstar_sup

def RecollementEquivalent {B A C B' A' C' : Type u}
    [Category.{v} B] [Category.{v} A] [Category.{v} C]
    [Category.{v} B'] [Category.{v} A'] [Category.{v} C']
    [Abelian B] [Abelian A] [Abelian C]
    [Abelian B'] [Abelian A'] [Abelian C']
    (R1 : Recollement B A C) (R2 : Recollement B' A' C') : Prop :=
  ∃ (Phi : A ⥤ A') (Theta : C ⥤ C'),
    FunctorEquiv Phi ∧ FunctorEquiv Theta ∧
      Nonempty (R1.jstar_sup.comp Theta ≅ Phi.comp R2.jstar_sup)

def claim_1 : Prop :=
  ∀ (B A C B' A' C' : Type u)
    [Category.{v} B] [Category.{v} A] [Category.{v} C]
    [Category.{v} B'] [Category.{v} A'] [Category.{v} C']
    [Abelian B] [Abelian A] [Abelian C]
    [Abelian B'] [Abelian A'] [Abelian C']
    (R1 : Recollement B A C) (R2 : Recollement B' A' C'),
    RecollementEquivalent R1 R2 ↔
      ∃ (Phi : A ⥤ A') (Psi : B ⥤ B') (Theta : C ⥤ C'),
        ExactEquivalence Phi ∧ ExactEquivalence Psi ∧ ExactEquivalence Theta ∧
        Nonempty (R1.istar_sub.comp Phi ≅ Psi.comp R2.istar_sub) ∧
        Nonempty (Phi.comp R2.istar_sup ≅ R1.istar_sup.comp Psi) ∧
        Nonempty (Phi.comp R2.istar_bang ≅ R1.istar_bang.comp Psi) ∧
        Nonempty (R1.jstar_bang.comp Phi ≅ Theta.comp R2.jstar_bang) ∧
        Nonempty (Phi.comp R2.jstar_sup ≅ R1.jstar_sup.comp Theta) ∧
        Nonempty (R1.jstar_sub.comp Phi ≅ Theta.comp R2.jstar_sub)

end Audit.A3543s7
