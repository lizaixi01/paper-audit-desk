import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s2

open CategoryTheory CategoryTheory.Limits

universe u v

def pairMap {M : Type u} [Category.{v} M] (P : M × M ⥤ M)
    {A B X Y : M} (f : A ⟶ B) (g : X ⟶ Y) :
    P.obj (A, X) ⟶ P.obj (B, Y) :=
  P.map (X := (A, X)) (Y := (B, Y)) (f, g)

structure RightSkewData (M : Type u) [Category.{v} M] where
  tensor : M × M ⥤ M
  unitObj : M
  assoc : ∀ A B C : M, tensor.obj (A, tensor.obj (B,C)) ⟶ tensor.obj (tensor.obj (A,B),C)
  leftUnit : ∀ A : M, A ⟶ tensor.obj (unitObj,A)
  rightUnit : ∀ A : M, tensor.obj (A,unitObj) ⟶ A
  assoc_nat : ∀ {A A' B B' C C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    pairMap tensor f (pairMap tensor g h) ≫ assoc A' B' C' =
      assoc A B C ≫ pairMap tensor (pairMap tensor f g) h
  left_nat : ∀ {A B : M} (f : A ⟶ B),
    f ≫ leftUnit B = leftUnit A ≫ pairMap tensor (𝟙 unitObj) f
  right_nat : ∀ {A B : M} (f : A ⟶ B),
    pairMap tensor f (𝟙 unitObj) ≫ rightUnit B = rightUnit A ≫ f
  pentagon : ∀ A B C D : M,
    pairMap tensor (𝟙 A) (assoc B C D) ≫
      assoc A (tensor.obj (B,C)) D ≫ pairMap tensor (assoc A B C) (𝟙 D) =
        assoc A B (tensor.obj (C,D)) ≫ assoc (tensor.obj (A,B)) C D
  left_assoc : ∀ A B : M, leftUnit (tensor.obj (A,B)) ≫ assoc unitObj A B =
    pairMap tensor (leftUnit A) (𝟙 B)
  right_assoc : ∀ A B : M, assoc A B unitObj ≫ rightUnit (tensor.obj (A,B)) =
    pairMap tensor (𝟙 A) (rightUnit B)
  middle_unit : ∀ A B : M,
    pairMap tensor (𝟙 A) (leftUnit B) ≫ assoc A unitObj B ≫
      pairMap tensor (rightUnit A) (𝟙 B) = 𝟙 (tensor.obj (A,B))
  unit_unit : leftUnit unitObj ≫ rightUnit unitObj = 𝟙 unitObj

universe u' v'

structure RightMonoidalMap {M : Type u} {N : Type u'} [Category.{v} M] [Category.{v'} N]
    (S : RightSkewData M) (D : RightSkewData N) (F : M ⥤ N) where
  unit : D.unitObj ⟶ F.obj S.unitObj
  tensor : ∀ X Y : M, D.tensor.obj (F.obj X,F.obj Y) ⟶ F.obj (S.tensor.obj (X,Y))
  naturality : ∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    pairMap D.tensor (F.map f) (F.map g) ≫ tensor X' Y' =
      tensor X Y ≫ F.map (pairMap S.tensor f g)
  assoc : ∀ X Y Z : M,
    pairMap D.tensor (𝟙 (F.obj X)) (tensor Y Z) ≫ tensor X (S.tensor.obj (Y,Z)) ≫
      F.map (S.assoc X Y Z) =
    D.assoc (F.obj X) (F.obj Y) (F.obj Z) ≫
      pairMap D.tensor (tensor X Y) (𝟙 (F.obj Z)) ≫ tensor (S.tensor.obj (X,Y)) Z
  leftUnit : ∀ X : M,
    D.leftUnit (F.obj X) ≫ pairMap D.tensor unit (𝟙 (F.obj X)) ≫ tensor S.unitObj X =
      F.map (S.leftUnit X)
  rightUnit : ∀ X : M,
    pairMap D.tensor (𝟙 (F.obj X)) unit ≫ tensor X S.unitObj ≫ F.map (S.rightUnit X) =
      D.rightUnit (F.obj X)

structure RightOpmonoidalMap {M : Type u} {N : Type u'} [Category.{v} M] [Category.{v'} N]
    (S : RightSkewData M) (D : RightSkewData N) (F : M ⥤ N) where
  unit : F.obj S.unitObj ⟶ D.unitObj
  tensor : ∀ X Y : M, F.obj (S.tensor.obj (X,Y)) ⟶ D.tensor.obj (F.obj X,F.obj Y)
  naturality : ∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    F.map (pairMap S.tensor f g) ≫ tensor X' Y' =
      tensor X Y ≫ pairMap D.tensor (F.map f) (F.map g)
  assoc : ∀ X Y Z : M,
    F.map (S.assoc X Y Z) ≫ tensor (S.tensor.obj (X,Y)) Z ≫
      pairMap D.tensor (tensor X Y) (𝟙 (F.obj Z)) =
    tensor X (S.tensor.obj (Y,Z)) ≫ pairMap D.tensor (𝟙 (F.obj X)) (tensor Y Z) ≫
      D.assoc (F.obj X) (F.obj Y) (F.obj Z)
  leftUnit : ∀ X : M,
    F.map (S.leftUnit X) ≫ tensor S.unitObj X ≫ pairMap D.tensor unit (𝟙 (F.obj X)) =
      D.leftUnit (F.obj X)
  rightUnit : ∀ X : M,
    tensor X S.unitObj ≫ pairMap D.tensor (𝟙 (F.obj X)) unit ≫ D.rightUnit (F.obj X) =
      F.map (S.rightUnit X)

def canonMul {M : Type u} [Category.{v} M] (S : RightSkewData M) (X : M) :
    S.tensor.obj (S.unitObj,S.tensor.obj (S.unitObj,X)) ⟶ S.tensor.obj (S.unitObj,X) :=
  S.assoc S.unitObj S.unitObj X ≫ pairMap S.tensor (S.rightUnit S.unitObj) (𝟙 X)

def canonComul {M : Type u} [Category.{v} M] (S : RightSkewData M) (X : M) :
    S.tensor.obj (X,S.unitObj) ⟶ S.tensor.obj (S.tensor.obj (X,S.unitObj),S.unitObj) :=
  pairMap S.tensor (𝟙 X) (S.leftUnit S.unitObj) ≫ S.assoc X S.unitObj S.unitObj

def claim_1 : Prop :=
  ∀ (M : Type 1) (N : Type 1) [Category.{0} M] [Category.{0} N]
    (S : RightSkewData M) (D : RightSkewData N) (F : M ⥤ N),
    (∀ d : RightMonoidalMap S D F,
      let φ := fun X => pairMap D.tensor d.unit (𝟙 (F.obj X)) ≫ d.tensor S.unitObj X
      (∀ {X Y : M} (f : X ⟶ Y), pairMap D.tensor (𝟙 D.unitObj) (F.map f) ≫ φ Y =
        φ X ≫ F.map (pairMap S.tensor (𝟙 S.unitObj) f)) ∧
      ∀ X : M, (D.leftUnit (F.obj X) ≫ φ X = F.map (S.leftUnit X)) ∧
        (pairMap D.tensor (𝟙 D.unitObj) (φ X) ≫ φ (S.tensor.obj (S.unitObj,X)) ≫
          F.map (canonMul S X) = canonMul D (F.obj X) ≫ φ X)) ∧
    (∀ d : RightOpmonoidalMap S D F,
      let ψ := fun X => d.tensor X S.unitObj ≫ pairMap D.tensor (𝟙 (F.obj X)) d.unit
      (∀ {X Y : M} (f : X ⟶ Y), F.map (pairMap S.tensor f (𝟙 S.unitObj)) ≫ ψ Y =
        ψ X ≫ pairMap D.tensor (F.map f) (𝟙 D.unitObj)) ∧
      ∀ X : M, (ψ X ≫ D.rightUnit (F.obj X) = F.map (S.rightUnit X)) ∧
        (ψ X ≫ canonComul D (F.obj X) = F.map (canonComul S X) ≫
          ψ (S.tensor.obj (X,S.unitObj)) ≫ pairMap D.tensor (ψ X) (𝟙 D.unitObj)))

end Audit.A3451s2
