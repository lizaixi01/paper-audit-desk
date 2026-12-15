import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s9

universe u

structure RingData where
  A : Type u
  ring : Ring A
  Mod : Type u
  proj : Mod → Prop
  ProjectiveMap : Type u
  source : ProjectiveMap → Mod
  target : ProjectiveMap → Mod
  source_proj : ∀ σ, proj (source σ)
  target_proj : ∀ σ, proj (target σ)
  coker : ProjectiveMap → Mod
  Presentation : Mod → Type u
  presentation_map : ∀ {X}, Presentation X → ProjectiveMap
  presentation_coker : ∀ {X} (ω : Presentation X), coker (presentation_map ω) = X
  surjHom : ProjectiveMap → Mod → Prop
  Dsigma : ProjectiveMap → Mod → Prop
  Dsigma_def : ∀ σ X, Dsigma σ X ↔ surjHom σ X
  Epi : Mod → Mod → Prop
  Extension : Mod → Mod → Mod → Prop
  Product : Type u → Mod → Mod
  ExtVanishes : Mod → Mod → Prop
  ExtOrth : Mod → Mod → Prop
  ExtOrth_def : ∀ T X, ExtOrth T X ↔ ExtVanishes T X
  DerivedHom : ProjectiveMap → Mod → Prop
  DerivedOrth : ProjectiveMap → ProjectiveMap → Prop
  DerivedOrth_def : ∀ σ ω, DerivedOrth σ ω ↔ DerivedHom σ (coker ω)

def claim_1 : Prop :=
  ∀ R : RingData,
    ∀ (σ : R.ProjectiveMap) (T : R.Mod), R.coker σ = T →
      (∀ X Y : R.Mod, R.Epi X Y → R.Dsigma σ X → R.Dsigma σ Y) ∧
      (∀ X Y Z : R.Mod, R.Extension X Y Z →
        R.Dsigma σ X → R.Dsigma σ Y → R.Dsigma σ Z) ∧
      (∀ (I : Type u) (X : R.Mod), R.Dsigma σ X → R.Dsigma σ (R.Product I X)) ∧
      (∀ X : R.Mod, R.Dsigma σ X → R.ExtOrth T X) ∧
      (∀ X : R.Mod,
        R.Dsigma σ X ↔
          (∃ ω : R.Presentation X, R.DerivedOrth σ (R.presentation_map ω)) ∧
          (∀ ω : R.Presentation X, R.DerivedOrth σ (R.presentation_map ω)))

end Audit.A2919s9
