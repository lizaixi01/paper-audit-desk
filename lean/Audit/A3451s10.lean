import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s10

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

structure EndAction {M : Type u} [Category.{v} M] (R : M) where
  carrier : M
  act : (R ⟶ R) → (carrier ⟶ carrier)
  act_id : act (𝟙 R) = 𝟙 carrier
  act_comp : ∀ r s : R ⟶ R, act (r ≫ s) = act r ≫ act s

def EndActionHom {M : Type u} [Category.{v} M] {R : M} (A B : EndAction R) :=
  {f : A.carrier ⟶ B.carrier // ∀ r, A.act r ≫ f = f ≫ B.act r}

instance {M : Type u} [Category.{v} M] (R : M) : Category.{v} (EndAction R) where
  Hom := EndActionHom
  id A := ⟨𝟙 A.carrier, fun r => by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun r => by
    rw [← Category.assoc, f.2 r, Category.assoc, g.2 r, Category.assoc]⟩
  id_comp f := by apply Subtype.ext; exact Category.id_comp f.1
  comp_id f := by apply Subtype.ext; exact Category.comp_id f.1
  assoc f g h := by apply Subtype.ext; exact Category.assoc f.1 g.1 h.1

def forgetAction {M : Type u} [Category.{v} M] (R : M) : EndAction R ⥤ M where
  obj X := X.carrier
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

def leftTensor {M : Type u} [Category.{v} M] (S : RightSkewData M) : M ⥤ M where
  obj X := S.tensor.obj (S.unitObj,X)
  map f := pairMap S.tensor (𝟙 S.unitObj) f
  map_id X := (S.tensor.map_id (S.unitObj,X))
  map_comp f g := by
    unfold pairMap
    rw [← S.tensor.map_comp]
    congr 1
    exact Prod.ext (Category.id_comp _).symm rfl

def rightTensor {M : Type u} [Category.{v} M] (S : RightSkewData M) : M ⥤ M where
  obj X := S.tensor.obj (X,S.unitObj)
  map f := pairMap S.tensor f (𝟙 S.unitObj)
  map_id X := (S.tensor.map_id (X,S.unitObj))
  map_comp f g := by
    unfold pairMap
    rw [← S.tensor.map_comp]
    congr 1
    exact Prod.ext rfl (Category.id_comp _).symm

def middleAction {M : Type u} [Category.{v} M] (S : RightSkewData M)
    (A B : M) (r : S.unitObj ⟶ S.unitObj) : S.tensor.obj (A,B) ⟶ S.tensor.obj (A,B) :=
  pairMap S.tensor (𝟙 A) (S.leftUnit B) ≫
    pairMap S.tensor (𝟙 A) (pairMap S.tensor r (𝟙 B)) ≫ S.assoc A S.unitObj B ≫
    pairMap S.tensor (S.rightUnit A) (𝟙 B)

def IsCanonicalMonad {M : Type u} [Category.{v} M] (S : RightSkewData M) (T : Monad M) : Prop :=
  T.toFunctor = leftTensor S ∧
  (∀ X : M, HEq (T.η.app X) (S.leftUnit X)) ∧
  ∀ X : M, HEq (T.μ.app X) (S.assoc S.unitObj S.unitObj X ≫
    pairMap S.tensor (S.rightUnit S.unitObj) (𝟙 X))

def IsActionQuotient {M : Type u} [Category.{v} M] (S : RightSkewData M)
    (T : Monad M) (hT : T.toFunctor = leftTensor S)
    (Q : EndAction S.unitObj ⥤ EndAction S.unitObj)
    (κ : forgetAction S.unitObj ⋙ T.toFunctor ⟶ Q ⋙ forgetAction S.unitObj) : Prop :=
  ∀ X : EndAction S.unitObj,
    let e : T.obj X.carrier = S.tensor.obj (S.unitObj,X.carrier) :=
      congrArg (fun F : M ⥤ M => F.obj X.carrier) hT
    let q := eqToHom e.symm ≫ κ.app X
    let a := fun r => middleAction S S.unitObj X.carrier r
    let b := fun r => pairMap S.tensor (𝟙 S.unitObj) (X.act r)
    (∀ r, a r ≫ q = b r ≫ q) ∧
    (∀ r, pairMap S.tensor r (𝟙 X.carrier) ≫ q = q ≫ (Q.obj X).act r) ∧
    ∀ (Y : M) (p : S.tensor.obj (S.unitObj,X.carrier) ⟶ Y),
      (∀ r, a r ≫ p = b r ≫ p) → ∃! f : (Q.obj X).carrier ⟶ Y, q ≫ f = p

def IsMonadComparison {M : Type u} [Category.{v} M] (R : M)
    (T : Monad M) (Q : Monad (EndAction R))
    (κ : forgetAction R ⋙ T.toFunctor ⟶ Q.toFunctor ⋙ forgetAction R) : Prop :=
  ∀ X : EndAction R,
    (T.η.app X.carrier ≫ κ.app X = (forgetAction R).map (Q.η.app X)) ∧
    (T.μ.app X.carrier ≫ κ.app X = T.map (κ.app X) ≫ κ.app (Q.obj X) ≫
      (forgetAction R).map (Q.μ.app X))

def claim_1 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (S : RightSkewData M) [HasColimits M]
    [PreservesColimitsOfShape WalkingParallelPair (leftTensor S)],
    ∃ (T : Monad M) (hT : IsCanonicalMonad S T)
      (Q : Monad (EndAction S.unitObj))
      (κ : forgetAction S.unitObj ⋙ T.toFunctor ⟶ Q.toFunctor ⋙ forgetAction S.unitObj),
      IsActionQuotient S T hT.1 Q.toFunctor κ ∧ IsMonadComparison S.unitObj T Q κ ∧
      (∀ (Q' : Monad (EndAction S.unitObj))
          (κ' : forgetAction S.unitObj ⋙ T.toFunctor ⟶ Q'.toFunctor ⋙ forgetAction S.unitObj),
        Q'.toFunctor = Q.toFunctor → HEq κ' κ → IsMonadComparison S.unitObj T Q' κ' → Q' = Q) ∧
      ∃ (K : Q.Algebra ⥤ T.Algebra) (F : T.Algebra ⥤ EndAction S.unitObj),
        K.IsEquivalence ∧
        K ⋙ Monad.forget T = Monad.forget Q ⋙ forgetAction S.unitObj ∧
        (∀ X : Q.Algebra, HEq (K.obj X).a (κ.app X.A ≫ (forgetAction S.unitObj).map X.a)) ∧
        K ⋙ F = Monad.forget Q ∧ F ⋙ forgetAction S.unitObj = Monad.forget T ∧
        (∀ (X : T.Algebra) (r : S.unitObj ⟶ S.unitObj),
          HEq ((F.obj X).act r) (S.leftUnit X.A ≫
            pairMap S.tensor r (𝟙 X.A) ≫ eqToHom
              (congrArg (fun G : M ⥤ M => G.obj X.A) hT.1).symm ≫ X.a)) ∧
        Nonempty (MonadicRightAdjoint F)

end Audit.A3451s10
