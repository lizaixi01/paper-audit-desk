import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s5

universe u

open CategoryTheory Limits

structure FullSubcat (𝒜 : Type u) [Category 𝒜] where
  mem : 𝒜 → Prop

def WellPowered (𝒜 : Type u) [Category 𝒜] : Prop :=
  ∀ X : 𝒜, Small.{0} (Subobject X)

def IsTorsionPair {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜]
    (X Y : FullSubcat 𝒜) : Prop :=
  (∀ {A B : 𝒜}, X.mem A → Y.mem B → ∀ f : A ⟶ B, f = 0) ∧
  ∀ A : 𝒜, ∃ XA : 𝒜, X.mem XA ∧ ∃ YA : 𝒜, Y.mem YA ∧
    ∃ s : ShortComplex 𝒜, s.X₁ = XA ∧ s.X₂ = A ∧ s.X₃ = YA ∧
      s.Exact ∧ Mono s.f ∧ Epi s.g

def IsTTFTriple {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜]
    (X Y Z : FullSubcat 𝒜) : Prop :=
  IsTorsionPair X Y ∧ IsTorsionPair Y Z

def IsKernelMap {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜]
    {A B C : 𝒜} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∀ {T : 𝒜} (h : T ⟶ B), h ≫ g = 0 → ∃! u : T ⟶ A, u ≫ f = h

def IsCokernelMap {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜]
    {A B C : 𝒜} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∀ {T : 𝒜} (h : B ⟶ T), f ≫ h = 0 → ∃! u : C ⟶ T, g ≫ u = h

def IsLeftExact {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜] (F : 𝒜 ⥤ 𝒜) : Prop :=
  (∀ {Z : 𝒜}, IsZero Z → IsZero (F.obj Z)) ∧
  ∀ {A B C : 𝒜} (f : A ⟶ B) (g : B ⟶ C), Mono f → Epi g →
    IsKernelMap f g → Mono (F.map f) ∧ IsKernelMap (F.map f) (F.map g)

def IsRightExact {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜] (F : 𝒜 ⥤ 𝒜) : Prop :=
  (∀ {Z : 𝒜}, IsZero Z → IsZero (F.obj Z)) ∧
  ∀ {A B C : 𝒜} (f : A ⟶ B) (g : B ⟶ C), Mono f → Epi g →
    IsCokernelMap f g → Epi (F.map g) ∧ IsCokernelMap (F.map f) (F.map g)

def PreservesProducts {𝒜 : Type u} [Category 𝒜] (F : 𝒜 ⥤ 𝒜) : Prop :=
  ∀ {ι : Type u} (X : ι → 𝒜) (c : Cone (Discrete.functor X)),
    IsLimit c → Nonempty (IsLimit (F.mapCone c))

def PreservesCoproducts {𝒜 : Type u} [Category 𝒜] (F : 𝒜 ⥤ 𝒜) : Prop :=
  ∀ {ι : Type u} (X : ι → 𝒜) (c : Cocone (Discrete.functor X)),
    IsColimit c → Nonempty (IsColimit (F.mapCocone c))

def IsRadical {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜] [HasLimits 𝒜] [HasColimits 𝒜]
    (F : 𝒜 ⥤ 𝒜) : Prop :=
  ∃ μ : F ⟶ 𝟭 𝒜, (∀ A : 𝒜, Mono (μ.app A)) ∧
    ∀ A : 𝒜, IsZero (F.obj (cokernel (μ.app A)))

def IsCoradical {𝒜 : Type u} [Category 𝒜] [Abelian 𝒜] [HasLimits 𝒜] [HasColimits 𝒜]
    (G : 𝒜 ⥤ 𝒜) : Prop :=
  ∃ ν : 𝟭 𝒜 ⟶ G, (∀ A : 𝒜, Epi (ν.app A)) ∧
    ∀ A : 𝒜, IsZero (G.obj (kernel (ν.app A)))

def TTFType (𝒜 : Type u) [Category 𝒜] [Abelian 𝒜] : Type u :=
  { t : FullSubcat 𝒜 × FullSubcat 𝒜 × FullSubcat 𝒜 //
      IsTTFTriple t.1 t.2.1 t.2.2 }

def LeftExactRadicalType (𝒜 : Type u) [Category 𝒜] [Abelian 𝒜]
    [HasLimits 𝒜] [HasColimits 𝒜] : Type u :=
  { F : 𝒜 ⥤ 𝒜 // IsLeftExact F ∧ IsRadical F ∧ PreservesProducts F }

def RightExactCoradicalType (𝒜 : Type u) [Category 𝒜] [Abelian 𝒜]
    [HasLimits 𝒜] [HasColimits 𝒜] : Type u :=
  { G : 𝒜 ⥤ 𝒜 // IsRightExact G ∧ IsCoradical G ∧ PreservesCoproducts G }

def claim_1 : Prop :=
  ∀ (𝒜 : Type u) [Category 𝒜] [Abelian 𝒜] [HasLimits 𝒜] [HasColimits 𝒜],
    WellPowered 𝒜 →
    Nonempty (TTFType 𝒜 ≃ LeftExactRadicalType 𝒜) ∧
    Nonempty (TTFType 𝒜 ≃ RightExactCoradicalType 𝒜) ∧
    Nonempty (LeftExactRadicalType 𝒜 ≃ RightExactCoradicalType 𝒜)

end Audit.A3543s5
