import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s1

universe v u

open CategoryTheory Limits

def ShortExactSeq {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
    {X A Y : 𝒜} (f : X ⟶ A) (g : A ⟶ Y) : Prop :=
  Mono f ∧ Epi g ∧ f ≫ g = 0 ∧
    ∀ (W : 𝒜) (h : W ⟶ A), h ≫ g = 0 → ∃ k : W ⟶ X, k ≫ f = h

def IsTorsionPair (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    (X Y : 𝒜 → Prop) : Prop :=
  (∀ (A B : 𝒜), X A → Y B → ∀ f : A ⟶ B, f = 0) ∧
  ∀ A : 𝒜, ∃ (XA YA : 𝒜) (f : XA ⟶ A) (g : A ⟶ YA),
    X XA ∧ Y YA ∧ ShortExactSeq f g

def IsTorsionClass (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    (X : 𝒜 → Prop) : Prop :=
  ∃ Y : 𝒜 → Prop, IsTorsionPair 𝒜 X Y

def IsTorsionFreeClass (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    (Y : 𝒜 → Prop) : Prop :=
  ∃ X : 𝒜 → Prop, IsTorsionPair 𝒜 X Y

def IsWellPowered (𝒜 : Type u) [Category.{v} 𝒜] : Prop :=
  ∀ A : 𝒜, Small.{v} (Subobject A)

def ClosedUnderQuotients (𝒜 : Type u) [Category.{v} 𝒜] (X : 𝒜 → Prop) : Prop :=
  ∀ (A B : 𝒜), X A → ∀ q : A ⟶ B, Epi q → X B

def ClosedUnderSubobjects (𝒜 : Type u) [Category.{v} 𝒜] (X : 𝒜 → Prop) : Prop :=
  ∀ (A B : 𝒜), X B → ∀ m : A ⟶ B, Mono m → X A

def ClosedUnderExtensions (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    (X : 𝒜 → Prop) : Prop :=
  ∀ (A B C : 𝒜) (f : A ⟶ B) (g : B ⟶ C),
    X A → X C → ShortExactSeq f g → X B

def ClosedUnderCoproducts (𝒜 : Type u) [Category.{v} 𝒜]
    [HasColimitsOfSize.{v, v} 𝒜] (X : 𝒜 → Prop) : Prop :=
  ∀ (ι : Type v) (F : ι → 𝒜), (∀ i, X (F i)) →
    X (colimit (Discrete.functor F))

def ClosedUnderProducts (𝒜 : Type u) [Category.{v} 𝒜]
    [HasLimitsOfSize.{v, v} 𝒜] (X : 𝒜 → Prop) : Prop :=
  ∀ (ι : Type v) (F : ι → 𝒜), (∀ i, X (F i)) →
    X (limit (Discrete.functor F))

def claim_1 : Prop :=
  ∀ (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
    [HasLimitsOfSize.{v, v} 𝒜] [HasColimitsOfSize.{v, v} 𝒜],
    IsWellPowered 𝒜 →
    ∀ X : 𝒜 → Prop,
      (IsTorsionClass 𝒜 X ↔
        (ClosedUnderQuotients 𝒜 X ∧ ClosedUnderExtensions 𝒜 X ∧
          ClosedUnderCoproducts 𝒜 X)) ∧
      (IsTorsionFreeClass 𝒜 X ↔
        (ClosedUnderSubobjects 𝒜 X ∧ ClosedUnderExtensions 𝒜 X ∧
          ClosedUnderProducts 𝒜 X))

end Audit.A3543s1
