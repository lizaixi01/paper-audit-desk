import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s9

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

def respectsAction {M : Type u} [Category.{v} M] {R X Y : M}
    (a : (R ⟶ R) → (X ⟶ X)) (b : (R ⟶ R) → (Y ⟶ Y)) (f : X ⟶ Y) : Prop :=
  ∀ r : R ⟶ R, a r ≫ f = f ≫ b r

def FactorsThroughCenter {M : Type u} [Category.{v} M] {R X Y : M}
    (a : (R ⟶ R) → (X ⟶ X)) (b l ρ : (R ⟶ R) → (Y ⟶ Y)) (Δ : X ⟶ Y) : Prop :=
  actionLaws a ∧ actionLaws b ∧ respectsAction a b Δ ∧
  ∃ (Z : M) (j : Z ⟶ Y) (e : (R ⟶ R) → (Z ⟶ Z)),
    actionLaws e ∧ respectsAction e b j ∧ (∀ r, j ≫ l r = j ≫ ρ r) ∧
    (∀ (U : M) (f : U ⟶ Y), (∀ r, f ≫ l r = f ≫ ρ r) → ∃! g : U ⟶ Z, g ≫ j = f) ∧
    ∃! k : X ⟶ Z, respectsAction a e k ∧ k ≫ j = Δ

def FactorsThroughQuotient {M : Type u} [Category.{v} M] {R X Y : M}
    (a l ρ : (R ⟶ R) → (X ⟶ X)) (b : (R ⟶ R) → (Y ⟶ Y)) (actionMap : X ⟶ Y) : Prop :=
  actionLaws a ∧ actionLaws b ∧ respectsAction a b actionMap ∧
  ∃ (Z : M) (q : X ⟶ Z) (e : (R ⟶ R) → (Z ⟶ Z)),
    actionLaws e ∧ respectsAction a e q ∧ (∀ r, l r ≫ q = ρ r ≫ q) ∧
    (∀ (U : M) (f : X ⟶ U), (∀ r, l r ≫ f = ρ r ≫ f) → ∃! g : Z ⟶ U, q ≫ g = f) ∧
    ∃! k : Z ⟶ Y, respectsAction e b k ∧ q ≫ k = actionMap

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (S : RightSkewData M),
    (∀ [HasLimits M] (L : M) (Δ : L ⟶ S.tensor.obj (L,S.unitObj)),
      Δ ≫ S.rightUnit L = 𝟙 L →
      Δ ≫ canonicalComultiplication S L = Δ ≫ pairMap S.tensor Δ (𝟙 S.unitObj) →
      let inducedL := fun r => Δ ≫ pairMap S.tensor (𝟙 L) r ≫ S.rightUnit L
      FactorsThroughCenter inducedL (fun r => pairMap S.tensor (𝟙 L) r)
        (fun r => pairMap S.tensor (inducedL r) (𝟙 S.unitObj)) (middleAction S L S.unitObj) Δ) ∧
    (∀ [HasColimits M] (X : M) (actionMap : S.tensor.obj (S.unitObj,X) ⟶ X),
      S.leftUnit X ≫ actionMap = 𝟙 X →
      canonicalMultiplication S X ≫ actionMap = pairMap S.tensor (𝟙 S.unitObj) actionMap ≫ actionMap →
      let inducedX := fun r => S.leftUnit X ≫ pairMap S.tensor r (𝟙 X) ≫ actionMap
      FactorsThroughQuotient (fun r => pairMap S.tensor r (𝟙 X))
        (middleAction S S.unitObj X) (fun r => pairMap S.tensor (𝟙 S.unitObj) (inducedX r)) inducedX actionMap)

end Audit.A3451s9
