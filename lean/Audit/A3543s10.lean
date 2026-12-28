import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s10

open CategoryTheory
open scoped CategoryTheory
universe u v

def AuxIsomorphic {C : Type u} [Category.{v} C] (X Y : C) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X), (f ≫ g = 𝟙 X) ∧ (g ≫ f = 𝟙 Y)

def AuxIsIsoMorphism {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, (f ≫ g = 𝟙 X) ∧ (g ≫ f = 𝟙 Y)

def AuxIsStrict {C : Type u} [Category.{v} C] (P : C → Prop) : Prop :=
  ∀ {X Y : C}, P X → AuxIsomorphic X Y → P Y

def AuxHomZero {C : Type u} [Category.{v} C] (X Y : C) : Prop :=
  Subsingleton (X ⟶ Y)

def AuxIsZeroObject {C : Type u} [Category.{v} C] (X : C) : Prop :=
  ∀ Y : C,
    (Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y)) ∧
    (Nonempty (Y ⟶ X) ∧ Subsingleton (Y ⟶ X))

def AuxMono {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ {T : C} (a b : T ⟶ X), a ≫ f = b ≫ f → a = b

def AuxEpi {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ {T : C} (a b : Y ⟶ T), f ≫ a = f ≫ b → a = b

def AuxIsShortExact {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  AuxMono f ∧ AuxEpi g ∧ f ≫ g = (0 : X ⟶ Z) ∧
  (∀ {T : C} (t : T ⟶ Y), t ≫ g = (0 : T ⟶ Z) →
    ∃ h : T ⟶ X, h ≫ f = t ∧
      (∀ h' : T ⟶ X, h' ≫ f = t → h' = h))

def AuxExt1Vanishes {C : Type u} [Category.{v} C] [Abelian C] (X Y : C) : Prop :=
  ∀ {E : C} (f : Y ⟶ E) (g : E ⟶ X),
    AuxIsShortExact f g → ∃ s : X ⟶ E, s ≫ g = 𝟙 X

def AuxDivisibleBy {C : Type u} [Category.{v} C] [Abelian C]
    (P : C → Prop) (D : C) : Prop :=
  ∀ {K M N : C} (f : K ⟶ M) (g : M ⟶ N),
    AuxIsShortExact f g → P N → ∀ h : K ⟶ D,
      ∃ h' : M ⟶ D, f ≫ h' = h

def AuxCodivisibleBy {C : Type u} [Category.{v} C] [Abelian C]
    (P : C → Prop) (D : C) : Prop :=
  ∀ {K M N : C} (f : K ⟶ M) (g : M ⟶ N),
    AuxIsShortExact f g → P K → ∀ h : D ⟶ N,
      ∃ h' : D ⟶ M, h' ≫ g = h

def AuxLeftPerp {C : Type u} [Category.{v} C] [Abelian C] (P : C → Prop) : C → Prop :=
  fun X => ∀ Y : C, P Y → AuxHomZero X Y ∧ AuxExt1Vanishes X Y

def AuxRightPerp {C : Type u} [Category.{v} C] [Abelian C] (P : C → Prop) : C → Prop :=
  fun X => ∀ Y : C, P Y → AuxHomZero Y X ∧ AuxExt1Vanishes Y X

def AuxEssentialImage {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (Y : D) : Prop :=
  ∃ X : C, AuxIsomorphic (F.obj X) Y

def AuxFunctorKernel {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (X : C) : Prop :=
  AuxIsZeroObject (F.obj X)

def AuxIsSerreSubcategory {C : Type u} [Category.{v} C] [Abelian C]
    (P : C → Prop) : Prop :=
  AuxIsStrict P ∧
  (∀ {X Y : C} (f : Y ⟶ X), AuxMono f → P X → P Y) ∧
  (∀ {X Y : C} (f : X ⟶ Y), AuxEpi f → P X → P Y) ∧
  (∀ {X E Z : C} (f : X ⟶ E) (g : E ⟶ Z),
    AuxIsShortExact f g → P X → P Z → P E)

def AuxIsAdditiveFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) : Prop :=
  ∀ {X Y : C} (f g : X ⟶ Y), F.map (f + g) = F.map f + F.map g

def AuxIsFullyFaithful {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : Prop :=
  ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => F.map f)

def AuxIsEquivalenceFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : Prop :=
  AuxIsFullyFaithful F ∧
  ∀ Y : D, ∃ X : C, AuxIsomorphic (F.obj X) Y

def AuxIsExactFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    AuxIsShortExact f g → AuxIsShortExact (F.map f) (F.map g)

def AuxIsNaturalIso {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F G : C ⥤ D) : Prop :=
  ∃ η : (∀ X : C, F.obj X ⟶ G.obj X),
    (∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ η Y = η X ≫ G.map f) ∧
    (∀ X : C, AuxIsIsoMorphism (η X))

def AuxCompNaturalIso {A C Q : Type u}
    [Category.{v} A] [Category.{v} C] [Category.{v} Q]
    (F : A ⥤ C) (E : C ⥤ Q) (H : A ⥤ Q) : Prop :=
  ∃ η : (∀ X : A, E.obj (F.obj X) ⟶ H.obj X),
    (∀ {X Y : A} (f : X ⟶ Y),
      E.map (F.map f) ≫ η Y = η X ≫ H.map f) ∧
    (∀ X : A, AuxIsIsoMorphism (η X))

def AuxIsAdjunction {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (G : D ⥤ C) : Prop :=
  ∃ (η : (∀ X : C, X ⟶ G.obj (F.obj X)))
    (ε : (∀ Y : D, F.obj (G.obj Y) ⟶ Y)),
    (∀ {X Y : C} (f : X ⟶ Y), f ≫ η Y = η X ≫ G.map (F.map f)) ∧
    (∀ {X Y : D} (f : X ⟶ Y), F.map (G.map f) ≫ ε Y = ε X ≫ f) ∧
    (∀ X : C, F.map (η X) ≫ ε (F.obj X) = 𝟙 (F.obj X)) ∧
    (∀ Y : D, η (G.obj Y) ≫ G.map (ε Y) = 𝟙 (G.obj Y))

def AuxIsTorsionPair {C : Type u} [Category.{v} C] [Abelian C]
    (Xtors Yfree : C → Prop) : Prop :=
  AuxIsStrict Xtors ∧ AuxIsStrict Yfree ∧
  (∀ {M N : C}, Xtors M → Yfree N → AuxHomZero M N) ∧
  (∀ A : C, ∃ (XA : C) (YA : C) (f : XA ⟶ A) (g : A ⟶ YA),
    Xtors XA ∧ Yfree YA ∧ AuxIsShortExact f g)

def AuxGiraudClass {C : Type u} [Category.{v} C] [Abelian C]
    (Xtors Yfree : C → Prop) : C → Prop :=
  fun D => Yfree D ∧ AuxDivisibleBy Xtors D

def AuxCoGiraudClass {C : Type u} [Category.{v} C] [Abelian C]
    (Xtors Yfree : C → Prop) : C → Prop :=
  fun D => Xtors D ∧ AuxCodivisibleBy Yfree D

def AuxIsRecollement {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C]
    (iStar : B ⥤ A) (iSharp : A ⥤ B) (iBang : A ⥤ B)
    (jSharp : A ⥤ C) (jBang : C ⥤ A) (jStarR : C ⥤ A) : Prop :=
  AuxIsAdditiveFunctor iStar ∧ AuxIsAdditiveFunctor iSharp ∧
  AuxIsAdditiveFunctor iBang ∧ AuxIsAdditiveFunctor jSharp ∧
  AuxIsAdditiveFunctor jBang ∧ AuxIsAdditiveFunctor jStarR ∧
  AuxIsAdjunction jBang jSharp ∧
  AuxIsAdjunction jSharp jStarR ∧
  AuxIsAdjunction iSharp iStar ∧
  AuxIsAdjunction iStar iBang ∧
  AuxIsFullyFaithful iStar ∧
  AuxIsFullyFaithful jBang ∧
  AuxIsFullyFaithful jStarR ∧
  (∀ X : A, AuxEssentialImage iStar X ↔ AuxFunctorKernel jSharp X)

def AuxIsGabrielQuotient {A : Type u} [Category.{v} A] [Abelian A]
    (P : A → Prop) (Q : Type u) [Category.{v} Q] [Abelian Q]
    (q : A ⥤ Q) : Prop :=
  AuxIsSerreSubcategory P ∧
  AuxIsAdditiveFunctor q ∧
  AuxIsExactFunctor q ∧
  (∀ Z : Q, ∃ X : A, AuxIsomorphic (q.obj X) Z) ∧
  (∀ X : A, P X ↔ AuxFunctorKernel q X) ∧
  (∀ (D : Type u) [Category.{v} D] [Abelian D] (H : A ⥤ D),
    AuxIsAdditiveFunctor H → AuxIsExactFunctor H →
    (∀ X : A, P X → AuxFunctorKernel H X) →
    ∃ Hb : Q ⥤ D,
      AuxIsAdditiveFunctor Hb ∧ AuxIsExactFunctor Hb ∧
      AuxCompNaturalIso q Hb H ∧
      (∀ Hb' : Q ⥤ D,
        AuxIsAdditiveFunctor Hb' → AuxIsExactFunctor Hb' →
        AuxCompNaturalIso q Hb' H →
        AuxIsNaturalIso Hb Hb'))

def AuxEquivOnComposite {A C Q : Type u}
    [Category.{v} A] [Category.{v} C] [Category.{v} Q]
    (P : A → Prop) (F : A ⥤ C) (E : C ⥤ Q) : Prop :=
  (∀ {X Y : A}, P X → P Y →
    Function.Bijective (fun f : X ⟶ Y => E.map (F.map f))) ∧
  (∀ Z : Q, ∃ X : A, P X ∧ AuxIsomorphic (E.obj (F.obj X)) Z)

def AuxInducesEquivalenceToQuotient
    {A C Q : Type u} [Category.{v} A] [Category.{v} C] [Category.{v} Q]
    [Abelian C] [Abelian Q]
    (F : A ⥤ C) (q : A ⥤ Q) (P : A → Prop) : Prop :=
  ∃ E : C ⥤ Q,
    AuxIsEquivalenceFunctor E ∧
    AuxIsAdditiveFunctor E ∧
    AuxIsExactFunctor E ∧
    AuxCompNaturalIso F E q ∧
    AuxEquivOnComposite P F E

def claim_1 : Prop :=
  ∀ {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C]
    (iStar : B ⥤ A) (iSharp : A ⥤ B) (iBang : A ⥤ B)
    (jSharp : A ⥤ C) (jBang : C ⥤ A) (jStarR : C ⥤ A),
    AuxIsRecollement iStar iSharp iBang jSharp jBang jStarR →
    (∀ X : A,
      AuxRightPerp (AuxEssentialImage iStar) X ↔
        AuxGiraudClass (AuxEssentialImage iStar) (AuxFunctorKernel iBang) X) ∧
    (∀ X : A,
      AuxGiraudClass (AuxEssentialImage iStar) (AuxFunctorKernel iBang) X ↔
        AuxEssentialImage jStarR X) ∧
    (∀ X : A,
      AuxLeftPerp (AuxEssentialImage iStar) X ↔
        AuxCoGiraudClass (AuxFunctorKernel iSharp) (AuxEssentialImage iStar) X) ∧
    (∀ X : A,
      AuxCoGiraudClass (AuxFunctorKernel iSharp) (AuxEssentialImage iStar) X ↔
        AuxEssentialImage jBang X) ∧
    (∀ (Q : Type u) [Category.{v} Q] [Abelian Q] (q : A ⥤ Q),
      AuxIsGabrielQuotient (AuxEssentialImage iStar) Q q →
      AuxInducesEquivalenceToQuotient jSharp q (AuxRightPerp (AuxEssentialImage iStar)) ∧
      AuxInducesEquivalenceToQuotient jSharp q (AuxLeftPerp (AuxEssentialImage iStar)) ∧
      AuxInducesEquivalenceToQuotient jSharp q
        (fun X : A => AuxFunctorKernel iSharp X ∧ AuxFunctorKernel iBang X))

end Audit.A3543s10
