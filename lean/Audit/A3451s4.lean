import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s4

open CategoryTheory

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

def canonicalMultiplication {M : Type u} [Category.{v} M] (S : RightSkewData M) (X : M) :
    S.tensor.obj (S.unitObj,S.tensor.obj (S.unitObj,X)) ⟶ S.tensor.obj (S.unitObj,X) :=
  S.assoc S.unitObj S.unitObj X ≫ pairMap S.tensor (S.rightUnit S.unitObj) (𝟙 X)

def canonicalComultiplication {M : Type u} [Category.{v} M] (S : RightSkewData M) (X : M) :
    S.tensor.obj (X,S.unitObj) ⟶ S.tensor.obj (S.tensor.obj (X,S.unitObj),S.unitObj) :=
  pairMap S.tensor (𝟙 X) (S.leftUnit S.unitObj) ≫ S.assoc X S.unitObj S.unitObj

def middleAction {M : Type u} [Category.{v} M] (S : RightSkewData M)
    (X Y : M) (r : S.unitObj ⟶ S.unitObj) : S.tensor.obj (X,Y) ⟶ S.tensor.obj (X,Y) :=
  pairMap S.tensor (𝟙 X) (S.leftUnit Y) ≫
    pairMap S.tensor (𝟙 X) (pairMap S.tensor r (𝟙 Y)) ≫ S.assoc X S.unitObj Y ≫
    pairMap S.tensor (S.rightUnit X) (𝟙 Y)

def actionLaws {M : Type u} [Category.{v} M] {R X : M}
    (a : (R ⟶ R) → (X ⟶ X)) : Prop :=
  a (𝟙 R) = 𝟙 X ∧ ∀ r s : R ⟶ R, a (r ≫ s) = a r ≫ a s

set_option maxHeartbeats 100000 in
def leftActionCompatibility {C : Type 1} [Category.{0} C] (S : RightSkewData C)
    (L M N : C) : Prop :=
  let R := S.unitObj
  let T := S.tensor
  ∀ (actL : (R ⟶ R) → (L ⟶ L)) (actM : (R ⟶ R) → (M ⟶ M))
    (actN : (R ⟶ R) → (N ⟶ N)),
    actionLaws actL → actionLaws actM → actionLaws actN →
    ∀ r : R ⟶ R,
      let a := actL r
      let b := actM r
      let c := actN r
      let g := S.assoc L M N
      let mulN := canonicalMultiplication S N
      let comulL := canonicalComultiplication S L
      g ≫ pairMap T (pairMap T a (𝟙 M)) (𝟙 N) =
        pairMap T a (𝟙 (T.obj (M,N))) ≫ g ∧
      g ≫ pairMap T (pairMap T (𝟙 L) b) (𝟙 N) =
        pairMap T (𝟙 L) (pairMap T b (𝟙 N)) ≫ g ∧
      g ≫ pairMap T (𝟙 (T.obj (L,M))) c =
        pairMap T (𝟙 L) (pairMap T (𝟙 M) c) ≫ g ∧
      S.leftUnit N ≫ pairMap T (𝟙 R) c = c ≫ S.leftUnit N ∧
      S.rightUnit L ≫ a = pairMap T a (𝟙 R) ≫ S.rightUnit L ∧
      mulN ≫ pairMap T r (𝟙 N) = pairMap T r (𝟙 (T.obj (R,N))) ≫ mulN ∧
      mulN ≫ pairMap T (𝟙 R) c = pairMap T (𝟙 R) (pairMap T (𝟙 R) c) ≫ mulN ∧
      comulL ≫ pairMap T (𝟙 (T.obj (L,R))) r = pairMap T (𝟙 L) r ≫ comulL ∧
      comulL ≫ pairMap T (pairMap T a (𝟙 R)) (𝟙 R) =
        pairMap T a (𝟙 R) ≫ comulL

set_option maxHeartbeats 100000 in
def rightActionCompatibility {C : Type 1} [Category.{0} C] (S : RightSkewData C)
    (L M N : C) : Prop :=
  let R := S.unitObj
  let T := S.tensor
  ∀ r : R ⟶ R,
    let g := S.assoc L M N
    let mulN := canonicalMultiplication S N
    let comulL := canonicalComultiplication S L
    let ρRN := middleAction S R N r
    let ρLR := middleAction S L R r
    g ≫ pairMap T (middleAction S L M r) (𝟙 N) =
      middleAction S L (T.obj (M,N)) r ≫ g ∧
    g ≫ middleAction S (T.obj (L,M)) N r =
      pairMap T (𝟙 L) (middleAction S M N r) ≫ g ∧
    S.leftUnit N ≫ ρRN = S.leftUnit N ≫ pairMap T r (𝟙 N) ∧
    ρLR ≫ S.rightUnit L = pairMap T (𝟙 L) r ≫ S.rightUnit L ∧
    mulN ≫ ρRN = pairMap T (𝟙 R) ρRN ≫ mulN ∧
    comulL ≫ pairMap T ρLR (𝟙 R) = ρLR ≫ comulL ∧
    middleAction S R (T.obj (R,N)) r ≫ mulN =
      pairMap T (𝟙 R) (pairMap T r (𝟙 N)) ≫ mulN ∧
    comulL ≫ middleAction S (T.obj (L,R)) R r =
      comulL ≫ pairMap T (pairMap T (𝟙 L) r) (𝟙 R)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] (S : RightSkewData C) (L M N : C),
    leftActionCompatibility S L M N ∧ rightActionCompatibility S L M N

end Audit.A3451s4
