import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s20

open CategoryTheory

universe u v

def pairMap {M : Type u} [Category.{v} M] (P : M × M ⥤ M)
    {A B X Y : M} (f : A ⟶ B) (g : X ⟶ Y) :
    P.obj (A, X) ⟶ P.obj (B, Y) :=
  P.map (X := (A, X)) (Y := (B, Y)) (f, g)

structure RightSkewData (M : Type u) [Category.{v} M] (R : M) where
  tensor : M × M ⥤ M
  assoc : ∀ A B C : M, tensor.obj (A, tensor.obj (B,C)) ⟶ tensor.obj (tensor.obj (A,B),C)
  leftUnit : ∀ A : M, A ⟶ tensor.obj (R,A)
  rightUnit : ∀ A : M, tensor.obj (A,R) ⟶ A
  assoc_nat : ∀ {A A' B B' C C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    pairMap tensor f (pairMap tensor g h) ≫ assoc A' B' C' =
      assoc A B C ≫ pairMap tensor (pairMap tensor f g) h
  left_nat : ∀ {A B : M} (f : A ⟶ B),
    f ≫ leftUnit B = leftUnit A ≫ pairMap tensor (𝟙 R) f
  right_nat : ∀ {A B : M} (f : A ⟶ B),
    pairMap tensor f (𝟙 R) ≫ rightUnit B = rightUnit A ≫ f
  pentagon : ∀ A B C D : M,
    pairMap tensor (𝟙 A) (assoc B C D) ≫
      assoc A (tensor.obj (B,C)) D ≫ pairMap tensor (assoc A B C) (𝟙 D) =
        assoc A B (tensor.obj (C,D)) ≫ assoc (tensor.obj (A,B)) C D
  left_assoc : ∀ A B : M, leftUnit (tensor.obj (A,B)) ≫ assoc R A B =
    pairMap tensor (leftUnit A) (𝟙 B)
  right_assoc : ∀ A B : M, assoc A B R ≫ rightUnit (tensor.obj (A,B)) =
    pairMap tensor (𝟙 A) (rightUnit B)
  middle_unit : ∀ A B : M,
    pairMap tensor (𝟙 A) (leftUnit B) ≫ assoc A R B ≫
      pairMap tensor (rightUnit A) (𝟙 B) = 𝟙 (tensor.obj (A,B))
  unit_unit : leftUnit R ≫ rightUnit R = 𝟙 R

universe u' v'

structure RightOpmonoidalMap {M : Type u} {N : Type u'} [Category.{v} M] [Category.{v'} N]
    {R : M} {Q : N} (S : RightSkewData M R) (D : RightSkewData N Q) (F : M ⥤ N) where
  unit : F.obj R ⟶ Q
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
    F.map (S.leftUnit X) ≫ tensor R X ≫ pairMap D.tensor unit (𝟙 (F.obj X)) =
      D.leftUnit (F.obj X)
  rightUnit : ∀ X : M,
    tensor X R ≫ pairMap D.tensor (𝟙 (F.obj X)) unit ≫ D.rightUnit (F.obj X) =
      F.map (S.rightUnit X)

def IsBimonadStructure {M : Type u} [Category.{v} M] {R : M} (S : RightSkewData M R) (O : Monad M)
    (D : RightOpmonoidalMap S S O.toFunctor) : Prop :=
  (O.η.app R ≫ D.unit = 𝟙 R) ∧
  (O.μ.app R ≫ D.unit = O.map D.unit ≫ D.unit) ∧
  ∀ X Y : M,
    (O.η.app (S.tensor.obj (X,Y)) ≫ D.tensor X Y =
      pairMap S.tensor (O.η.app X) (O.η.app Y)) ∧
    (O.μ.app (S.tensor.obj (X,Y)) ≫ D.tensor X Y =
      O.map (D.tensor X Y) ≫ D.tensor (O.obj X) (O.obj Y) ≫
        pairMap S.tensor (O.μ.app X) (O.μ.app Y))

def canonicalFunctor {C : Type u} [Category.{v} C] {R : C} (S : RightSkewData C R) : C ⥤ C :=
  ((Functor.const C).obj R).prod' (𝟭 C) ⋙ S.tensor

def canonicalMultiplication {C : Type u} [Category.{v} C] {R : C}
    (S : RightSkewData C R) (X : C) :
    (canonicalFunctor S).obj ((canonicalFunctor S).obj X) ⟶ (canonicalFunctor S).obj X :=
  S.assoc R R X ≫ pairMap S.tensor (S.rightUnit R) (𝟙 X)

abbrev RepresentingIso {C : Type u} [Category.{v} C] {R : C}
    (P S : RightSkewData C R) :=
  ∀ X Y : C, P.tensor.obj (X,(canonicalFunctor S).obj Y) ≅ S.tensor.obj (X,Y)

set_option maxHeartbeats 100000 in
def representingCoherence {C : Type 1} [Category.{0} C] {R : C}
    (P S : RightSkewData C R) (w : RepresentingIso P S) : Prop :=
  let T := canonicalFunctor S
  (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    pairMap P.tensor f (T.map g) ≫ (w X' Y').hom =
      (w X Y).hom ≫ pairMap S.tensor f g) ∧
  (∀ L M N : C,
    pairMap P.tensor (𝟙 L) (S.assoc R M N) ≫
      pairMap P.tensor (𝟙 L) (w (T.obj M) N).inv ≫
      P.assoc L (T.obj M) (T.obj N) ≫ (w (P.tensor.obj (L,T.obj M)) N).hom ≫
      pairMap S.tensor (w L M).hom (𝟙 N) =
    (w L (S.tensor.obj (M,N))).hom ≫ S.assoc L M N) ∧
  (∀ X : C, (w X R).hom ≫ S.rightUnit X =
    pairMap P.tensor (𝟙 X) (S.rightUnit R) ≫ P.rightUnit X)

set_option maxHeartbeats 100000 in
def opTensor {C : Type 1} [Category.{0} C] {R : C}
    (P S : RightSkewData C R) (w : RepresentingIso P S) (M N : C) :
    (canonicalFunctor S).obj (P.tensor.obj (M,N)) ⟶
      P.tensor.obj ((canonicalFunctor S).obj M,(canonicalFunctor S).obj N) :=
  let T := canonicalFunctor S
  T.map (pairMap P.tensor (𝟙 M) (S.leftUnit N)) ≫ T.map (w M N).hom ≫
    S.assoc R M N ≫ (w (T.obj M) N).inv

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] (R : C) (P S : RightSkewData C R),
    (∀ X Y Z : C, IsIso (P.assoc X Y Z)) →
    (∀ X : C, IsIso (P.leftUnit X) ∧ IsIso (P.rightUnit X)) →
    ∀ w : RepresentingIso P S, representingCoherence P S w →
      ∃ (T : Monad C) (D : RightOpmonoidalMap P P T.toFunctor),
        T.toFunctor = canonicalFunctor S ∧
        (∀ X : C, HEq (T.η.app X) (S.leftUnit X)) ∧
        (∀ X : C, HEq (T.μ.app X) (canonicalMultiplication S X)) ∧
        (∀ M N : C, HEq (D.tensor M N) (opTensor P S w M N)) ∧
        HEq D.unit (S.rightUnit R) ∧ IsBimonadStructure P T D

end Audit.A3451s20
