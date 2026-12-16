import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s1

open CategoryTheory Limits

universe u

def IsTorsionPair {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜] (𝒳 𝒴 : Set 𝒜) : Prop :=
  (∀ X ∈ 𝒳, ∀ Y ∈ 𝒴, ∀ f : X ⟶ Y, f = 0) ∧
  (∀ A : 𝒜, ∃ X ∈ 𝒳, ∃ Y ∈ 𝒴, ∃ (i : X ⟶ A) (p : A ⟶ Y) (h : i ≫ p = 0),
    ShortComplex.ShortExact (ShortComplex.mk i p h))

def IsTorsionClass {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜] (𝒳 : Set 𝒜) : Prop :=
  ∃ 𝒴 : Set 𝒜, IsTorsionPair 𝒳 𝒴

def IsTorsionFreeClass {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜] (𝒴 : Set 𝒜) : Prop :=
  ∃ 𝒳 : Set 𝒜, IsTorsionPair 𝒳 𝒴

def WellPoweredCat {𝒜 : Type u} [Category.{u, u} 𝒜] : Prop :=
  ∀ X : 𝒜, ∃ s : Set (Subobject X), ∀ t : Subobject X, t ∈ s

def ClosedUnderQuotients {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜] (𝒳 : Set 𝒜) : Prop :=
  ∀ {A B : 𝒜}, A ∈ 𝒳 → ∀ (f : A ⟶ B), Epi f → B ∈ 𝒳

def ClosedUnderSubobjects {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜] (𝒳 : Set 𝒜) : Prop :=
  ∀ {A B : 𝒜}, B ∈ 𝒳 → ∀ (f : A ⟶ B), Mono f → A ∈ 𝒳

def ClosedUnderExtensions {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜] (𝒳 : Set 𝒜) : Prop :=
  ∀ (S : ShortComplex 𝒜), ShortComplex.ShortExact S →
    S.X₁ ∈ 𝒳 → S.X₃ ∈ 𝒳 → S.X₂ ∈ 𝒳

def ClosedUnderCoproducts {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜]
    (𝒳 : Set 𝒜) : Prop :=
  ∀ {ι : Type u} (F : ι → 𝒜) [HasColimit (Discrete.functor F)],
    (∀ i, F i ∈ 𝒳) → colimit (Discrete.functor F) ∈ 𝒳

def ClosedUnderProducts {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜]
    (𝒳 : Set 𝒜) : Prop :=
  ∀ {ι : Type u} (F : ι → 𝒜) [HasLimit (Discrete.functor F)],
    (∀ i, F i ∈ 𝒳) → limit (Discrete.functor F) ∈ 𝒳

def claim_1 : Prop :=
  ∀ {𝒜 : Type u} [Category.{u, u} 𝒜] [Abelian 𝒜],
    (∀ {ι : Type u} (F : ι → 𝒜), HasLimit (Discrete.functor F)) →
    (∀ {ι : Type u} (F : ι → 𝒜), HasColimit (Discrete.functor F)) →
    WellPoweredCat (𝒜 := 𝒜) →
    ∀ 𝒳 : Set 𝒜,
      (IsTorsionClass 𝒳 ↔
        (ClosedUnderQuotients 𝒳 ∧ ClosedUnderExtensions 𝒳 ∧ ClosedUnderCoproducts 𝒳)) ∧
      (IsTorsionFreeClass 𝒳 ↔
        (ClosedUnderSubobjects 𝒳 ∧ ClosedUnderExtensions 𝒳 ∧ ClosedUnderProducts 𝒳))

end Audit.A3543s1
