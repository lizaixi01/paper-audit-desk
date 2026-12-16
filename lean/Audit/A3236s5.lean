import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s5

open CategoryTheory
open CategoryTheory.MonoidalCategory

universe v u

noncomputable def RigidPair (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    (M D : C) : Prop :=
  ∃ (Φ : ∀ N : C, (N ⊗ M ⟶ 𝟙_ C) ≃ (N ⟶ D)),
    (∀ (N N' : C) (f : N' ⟶ N) (g : N ⊗ M ⟶ 𝟙_ C),
      Φ N' ((f ▷ M) ≫ g) = f ≫ Φ N g) ∧
    ∃ (e : D ⊗ M ⟶ 𝟙_ C) (i : 𝟙_ C ⟶ M ⊗ D),
      Φ D e = 𝟙 D ∧
      ((λ_ M).inv ≫ (i ▷ M) ≫ (α_ M D M).hom ≫ (M ◁ e) ≫ (ρ_ M).hom = 𝟙 M) ∧
      ((ρ_ D).inv ≫ (D ◁ i) ≫ (α_ D M D).inv ≫ (e ▷ D) ≫ (λ_ D).hom = 𝟙 D)

noncomputable def RigidObj (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    (M : C) : Prop :=
  ∃ D : C, RigidPair C M D

noncomputable def claim_1 : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [Abelian C] [Linear ℂ C]
    (M N : C), RigidObj C M → RigidObj C N →
    RigidObj C (M ⊗ N) ∧
    ∀ (dM dN : C), RigidPair C M dM → RigidPair C N dN →
      RigidPair C (M ⊗ N) (dN ⊗ dM) ∧
      ∀ (dMN : C), RigidPair C (M ⊗ N) dMN → Nonempty (dMN ≅ dN ⊗ dM)

end Audit.A3236s5
