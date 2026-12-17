import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s11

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

def IsCanonicalComonad {M : Type u} [Category.{v} M] (S : RightSkewData M) (T : Comonad M) : Prop :=
  T.toFunctor = rightTensor S ∧
  (∀ X : M, HEq (T.ε.app X) (S.rightUnit X)) ∧
  ∀ X : M, HEq (T.δ.app X) (pairMap S.tensor (𝟙 X) (S.leftUnit S.unitObj) ≫
    S.assoc X S.unitObj S.unitObj)

def IsActionCenter {M : Type u} [Category.{v} M] (S : RightSkewData M)
    (T : Comonad M) (hT : T.toFunctor = rightTensor S)
    (Q : EndAction S.unitObj ⥤ EndAction S.unitObj)
    (ζ : Q ⋙ forgetAction S.unitObj ⟶ forgetAction S.unitObj ⋙ T.toFunctor) : Prop :=
  ∀ X : EndAction S.unitObj,
    let e : T.obj X.carrier = S.tensor.obj (X.carrier,S.unitObj) :=
      congrArg (fun F : M ⥤ M => F.obj X.carrier) hT
    let j := ζ.app X ≫ eqToHom e
    let a := fun r => pairMap S.tensor (X.act r) (𝟙 S.unitObj)
    let b := fun r => middleAction S X.carrier S.unitObj r
    (∀ r, j ≫ a r = j ≫ b r) ∧
    (∀ r, (Q.obj X).act r ≫ j = j ≫ pairMap S.tensor (𝟙 X.carrier) r) ∧
    ∀ (Y : M) (p : Y ⟶ S.tensor.obj (X.carrier,S.unitObj)),
      (∀ r, p ≫ a r = p ≫ b r) → ∃! f : Y ⟶ (Q.obj X).carrier, f ≫ j = p

def IsComonadComparison {M : Type u} [Category.{v} M] (R : M)
    (T : Comonad M) (Q : Comonad (EndAction R))
    (ζ : Q.toFunctor ⋙ forgetAction R ⟶ forgetAction R ⋙ T.toFunctor) : Prop :=
  ∀ X : EndAction R,
    (ζ.app X ≫ T.ε.app X.carrier = (forgetAction R).map (Q.ε.app X)) ∧
    (ζ.app X ≫ T.δ.app X.carrier = (forgetAction R).map (Q.δ.app X) ≫ ζ.app (Q.obj X) ≫
      T.map (ζ.app X))

def claim_1 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (S : RightSkewData M) [HasLimits M]
    [PreservesLimitsOfShape WalkingParallelPair (rightTensor S)],
    ∃ (T : Comonad M) (hT : IsCanonicalComonad S T)
      (Q : Comonad (EndAction S.unitObj))
      (ζ : Q.toFunctor ⋙ forgetAction S.unitObj ⟶ forgetAction S.unitObj ⋙ T.toFunctor),
      IsActionCenter S T hT.1 Q.toFunctor ζ ∧ IsComonadComparison S.unitObj T Q ζ ∧
      (∀ (Q' : Comonad (EndAction S.unitObj))
          (ζ' : Q'.toFunctor ⋙ forgetAction S.unitObj ⟶ forgetAction S.unitObj ⋙ T.toFunctor),
        Q'.toFunctor = Q.toFunctor → HEq ζ' ζ → IsComonadComparison S.unitObj T Q' ζ' → Q' = Q) ∧
      ∃ (K : Q.Coalgebra ⥤ T.Coalgebra) (F : T.Coalgebra ⥤ EndAction S.unitObj),
        K.IsEquivalence ∧
        K ⋙ Comonad.forget T = Comonad.forget Q ⋙ forgetAction S.unitObj ∧
        (∀ X : Q.Coalgebra, HEq (K.obj X).a ((forgetAction S.unitObj).map X.a ≫ ζ.app X.A)) ∧
        K ⋙ F = Comonad.forget Q ∧ F ⋙ forgetAction S.unitObj = Comonad.forget T ∧
        (∀ (X : T.Coalgebra) (r : S.unitObj ⟶ S.unitObj),
          HEq ((F.obj X).act r) (X.a ≫
            eqToHom (congrArg (fun G : M ⥤ M => G.obj X.A) hT.1) ≫
            pairMap S.tensor (𝟙 X.A) r ≫ S.rightUnit X.A)) ∧
        Nonempty (ComonadicLeftAdjoint F)

end Audit.A3451s11
