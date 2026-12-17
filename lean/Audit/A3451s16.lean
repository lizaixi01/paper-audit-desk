import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s16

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

def IsBimonadStructure {M : Type u} [Category.{v} M] (S : RightSkewData M) (O : Monad M)
    (D : RightOpmonoidalMap S S O.toFunctor) : Prop :=
  (O.η.app S.unitObj ≫ D.unit = 𝟙 S.unitObj) ∧
  (O.μ.app S.unitObj ≫ D.unit = O.map D.unit ≫ D.unit) ∧
  ∀ X Y : M,
    (O.η.app (S.tensor.obj (X,Y)) ≫ D.tensor X Y =
      pairMap S.tensor (O.η.app X) (O.η.app Y)) ∧
    (O.μ.app (S.tensor.obj (X,Y)) ≫ D.tensor X Y =
      O.map (D.tensor X Y) ≫ D.tensor (O.obj X) (O.obj Y) ≫
        pairMap S.tensor (O.μ.app X) (O.μ.app Y))

def twistedTensor {M : Type u} [Category.{v} M] (S : RightSkewData M) (O : Monad M) :
    M × M ⥤ M := (𝟭 M).prod O.toFunctor ⋙ S.tensor

def twistedAssociator {M : Type u} [Category.{v} M] (S : RightSkewData M) (O : Monad M)
    (D : RightOpmonoidalMap S S O.toFunctor) (X Y Z : M) :
    (twistedTensor S O).obj (X,(twistedTensor S O).obj (Y,Z)) ⟶
      (twistedTensor S O).obj ((twistedTensor S O).obj (X,Y),Z) :=
  pairMap S.tensor (𝟙 X) (D.tensor Y (O.obj Z)) ≫
    pairMap S.tensor (𝟙 X) (pairMap S.tensor (𝟙 (O.obj Y)) (O.μ.app Z)) ≫
    S.assoc X (O.obj Y) (O.obj Z)

def twistedRightUnit {M : Type u} [Category.{v} M] (S : RightSkewData M) (O : Monad M)
    (D : RightOpmonoidalMap S S O.toFunctor) (X : M) :
    (twistedTensor S O).obj (X,S.unitObj) ⟶ X :=
  pairMap S.tensor (𝟙 X) D.unit ≫ S.rightUnit X

def twistedCanonicalMul {M : Type u} [Category.{v} M] (S : RightSkewData M) (O : Monad M)
    (D : RightOpmonoidalMap S S O.toFunctor) (X : M) :
    S.tensor.obj (S.unitObj,O.obj (S.tensor.obj (S.unitObj,O.obj X))) ⟶
      S.tensor.obj (S.unitObj,O.obj X) :=
  twistedAssociator S O D S.unitObj S.unitObj X ≫
    pairMap S.tensor (twistedRightUnit S O D S.unitObj) (𝟙 (O.obj X))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (S : RightSkewData M),
    (∀ X Y Z : M, IsIso (S.assoc X Y Z)) →
    (∀ X : M, IsIso (S.leftUnit X) ∧ IsIso (S.rightUnit X)) →
    ∀ (O : Monad M) (D : RightOpmonoidalMap S S O.toFunctor), IsBimonadStructure S O D →
      (∃ W : RightSkewData M, W.tensor = twistedTensor S O ∧ W.unitObj = S.unitObj ∧
        (∀ X Y Z : M, HEq (W.assoc X Y Z) (twistedAssociator S O D X Y Z)) ∧
        (∀ X : M, HEq (W.leftUnit X) (O.η.app X ≫ S.leftUnit (O.obj X))) ∧
        (∀ X : M, HEq (W.rightUnit X) (twistedRightUnit S O D X))) ∧
      ((∀ {X Y : M} (f : X ⟶ Y), O.map f ≫ S.leftUnit (O.obj Y) =
        S.leftUnit (O.obj X) ≫ pairMap S.tensor (𝟙 S.unitObj) (O.map f)) ∧
      ∀ X : M, O.μ.app X ≫ S.leftUnit (O.obj X) =
        S.leftUnit (O.obj (O.obj X)) ≫ pairMap S.tensor (𝟙 S.unitObj) (O.map (S.leftUnit (O.obj X))) ≫
          twistedCanonicalMul S O D X)

end Audit.A3451s16
