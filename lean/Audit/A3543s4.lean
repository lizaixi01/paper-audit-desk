import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s4

open CategoryTheory

def ObjIso {C : Type} [Category.{0} C] (X Y : C) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y

def IsZeroObj {C : Type} [Category.{0} C] (X : C) : Prop :=
  ∀ Y : C,
    (Subsingleton (X ⟶ Y) ∧ Nonempty (X ⟶ Y)) ∧
    (Subsingleton (Y ⟶ X) ∧ Nonempty (Y ⟶ X))

def IsAdditiveFunctor {C D : Type} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) : Prop :=
  ∀ {X Y : C} (f g : X ⟶ Y), F.map (f + g) = F.map f + F.map g

def IsKernel {C : Type} [Category.{0} C] [Preadditive C]
    {X Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y) : Prop :=
  f ≫ g = 0 ∧
    ∀ {W : C} (h : W ⟶ Y), h ≫ g = 0 → ∃! u : W ⟶ X, u ≫ f = h

def IsCokernel {C : Type} [Category.{0} C] [Preadditive C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  f ≫ g = 0 ∧
    ∀ {W : C} (h : Y ⟶ W), f ≫ h = 0 → ∃! u : Z ⟶ W, g ≫ u = h

def IsShortExact {C : Type} [Category.{0} C] [Preadditive C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  IsKernel g f ∧ IsCokernel f g

def IsExactFour {C : Type} [Category.{0} C] [Preadditive C]
    {X0 X1 X2 X3 : C} (f : X0 ⟶ X1) (g : X1 ⟶ X2) (h : X2 ⟶ X3) : Prop :=
  IsKernel g f ∧ IsCokernel g h

def PreservesKernels {C D : Type} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) : Prop :=
  ∀ {X Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y),
    IsKernel g f → IsKernel (F.map g) (F.map f)

def PreservesCokernels {C D : Type} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    IsCokernel f g → IsCokernel (F.map f) (F.map g)

def IsExactFunctor {C D : Type} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) : Prop :=
  IsAdditiveFunctor F ∧ PreservesKernels F ∧ PreservesCokernels F

def IsStrictSubcategory {C : Type} [Category.{0} C] (S : C → Prop) : Prop :=
  ∀ {X Y : C}, S X → ObjIso X Y → S Y

def IsSerreSubcategory {C : Type} [Category.{0} C] [Preadditive C]
    (S : C → Prop) : Prop :=
  IsStrictSubcategory S ∧
  (∀ {X Y : C} (f : X ⟶ Y), Mono f → S Y → S X) ∧
  (∀ {X Y : C} (f : X ⟶ Y), Epi f → S X → S Y) ∧
  (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsShortExact f g → S X → S Z → S Y)

def InEssentialImage {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) (Y : D) : Prop :=
  ∃ X : C, ObjIso (F.obj X) Y

def InFunctorKernel {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) (X : C) : Prop :=
  IsZeroObj (F.obj X)

def FullyFaithfulFunctor {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) : Prop :=
  ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => F.map f)

def EssentiallySurjective {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) : Prop :=
  ∀ Y : D, ∃ X : C, ObjIso (F.obj X) Y

def FunctorsNaturallyIso {C D : Type} [Category.{0} C] [Category.{0} D]
    (F G : C ⥤ D) : Prop :=
  ∃ (α : NatTrans F G) (β : NatTrans G F),
    (∀ X : C, α.app X ≫ β.app X = 𝟙 (F.obj X)) ∧
    (∀ X : C, β.app X ≫ α.app X = 𝟙 (G.obj X))

def IsZeroFunctor {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) : Prop :=
  ∀ X : C, IsZeroObj (F.obj X)

structure Recollement (B A C : Type)
    [Category.{0} B] [Category.{0} A] [Category.{0} C]
    [Abelian B] [Abelian A] [Abelian C] where
  iStar : B ⥤ A
  jStar : A ⥤ C
  iSupStar : A ⥤ B
  iSupBang : A ⥤ B
  jSubBang : C ⥤ A
  jSubStar : C ⥤ A
  jSupBang : C ⥤ A
  adj_jSubBang_jStar : Adjunction jSubBang jStar
  adj_jStar_jSubStar : Adjunction jStar jSubStar
  adj_iSupStar_iStar : Adjunction iSupStar iStar
  adj_iStar_iSupBang : Adjunction iStar iSupBang
  iStar_additive : IsAdditiveFunctor iStar
  jStar_additive : IsAdditiveFunctor jStar
  iSupStar_additive : IsAdditiveFunctor iSupStar
  iSupBang_additive : IsAdditiveFunctor iSupBang
  jSubBang_additive : IsAdditiveFunctor jSubBang
  jSubStar_additive : IsAdditiveFunctor jSubStar
  iStar_fullyFaithful : FullyFaithfulFunctor iStar
  jSupBang_fullyFaithful : FullyFaithfulFunctor jSupBang
  jSubStar_fullyFaithful : FullyFaithfulFunctor jSubStar
  image_eq_kernel : ∀ X : A, InEssentialImage iStar X ↔ InFunctorKernel jStar X

def EssentialImagePredicate {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) : D → Prop :=
  fun Y => InEssentialImage F Y

def IsSerreQuotient {A Q : Type}
    [Category.{0} A] [Category.{0} Q] [Abelian A] [Abelian Q]
    (q : A ⥤ Q) (S : A → Prop) : Prop :=
  IsSerreSubcategory S ∧
  IsExactFunctor q ∧
  EssentiallySurjective q ∧
  (∀ X : A, IsZeroObj (q.obj X) ↔ S X) ∧
  (∀ (D : Type) [Category.{0} D] [Abelian D] (F : A ⥤ D),
    IsExactFunctor F →
    (∀ X : A, S X → IsZeroObj (F.obj X)) →
    ∃ G : Q ⥤ D,
      IsExactFunctor G ∧
      FunctorsNaturallyIso (q ⋙ G) F ∧
      (∀ G' : Q ⥤ D,
        IsExactFunctor G' →
        FunctorsNaturallyIso (q ⋙ G') F →
        FunctorsNaturallyIso G G'))

def claim_1 : Prop :=
  ∀ (B A C : Type)
    [Category.{0} B] [Category.{0} A] [Category.{0} C]
    [Abelian B] [Abelian A] [Abelian C]
    (R : Recollement B A C),
    (IsExactFunctor R.iStar ∧ IsExactFunctor R.jStar) ∧
    (IsZeroFunctor (R.jSubBang ⋙ R.iSupStar) ∧
     IsZeroFunctor (R.jSubStar ⋙ R.iSupBang) ∧
     FunctorsNaturallyIso (R.jSubBang ⋙ R.jStar) (Functor.id C) ∧
     FunctorsNaturallyIso (R.jSubStar ⋙ R.jStar) (Functor.id C) ∧
     FunctorsNaturallyIso (R.iStar ⋙ R.iSupBang) (Functor.id B) ∧
     FunctorsNaturallyIso (R.iStar ⋙ R.iSupStar) (Functor.id B)) ∧
    (IsSerreSubcategory (EssentialImagePredicate R.iStar) ∧
     IsSerreQuotient R.jStar (EssentialImagePredicate R.iStar) ∧
     (∃ L : C ⥤ A, Nonempty (Adjunction L R.jStar)) ∧
     (∃ Rj : C ⥤ A, Nonempty (Adjunction R.jStar Rj))) ∧
    (∀ X : A,
      (∃ (B0 : B) (f : R.iStar.obj B0 ⟶ R.jSubBang.obj (R.jStar.obj X)),
        IsExactFour f
          (R.adj_jSubBang_jStar.counit.app X)
          (R.adj_iSupStar_iStar.unit.app X)) ∧
      (∃ (B1 : B) (h : R.jSubStar.obj (R.jStar.obj X) ⟶ R.iStar.obj B1),
        IsExactFour
          (R.adj_iStar_iSupBang.counit.app X)
          (R.adj_jStar_jSubStar.unit.app X)
          h))

end Audit.A3543s4
