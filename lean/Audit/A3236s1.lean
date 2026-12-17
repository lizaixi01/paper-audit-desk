import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s1

open CategoryTheory CategoryTheory.MonoidalCategory

structure WeaklyRigidData {C : Type} [Category.{0} C] [MonoidalCategory C] (M : C) where
  dual : C
  homEquiv : ∀ N : C, (N ⊗ M ⟶ 𝟙_ C) ≃ (N ⟶ dual)
  naturality : ∀ {N₁ N₂ : C} (f : N₁ ⟶ N₂) (g : N₂ ⊗ M ⟶ 𝟙_ C),
    homEquiv N₁ (tensorHom f (𝟙 M) ≫ g) = f ≫ homEquiv N₂ g

def isWeaklyRigid {C : Type} [Category.{0} C] [MonoidalCategory C] (M : C) : Prop :=
  Nonempty (WeaklyRigidData M)

def isRigid {C : Type} [Category.{0} C] [MonoidalCategory C] (M : C) : Prop :=
  ∃ (w : WeaklyRigidData M) (i_M : 𝟙_ C ⟶ M ⊗ w.dual),
    let e_M : w.dual ⊗ M ⟶ 𝟙_ C := (w.homEquiv w.dual).symm (𝟙 w.dual)
    (λ_ M).inv ≫
      tensorHom i_M (𝟙 M) ≫
      (α_ M w.dual M).hom ≫
      tensorHom (𝟙 M) e_M ≫
      (ρ_ M).hom = 𝟙 M ∧
    (ρ_ w.dual).inv ≫
      tensorHom (𝟙 w.dual) i_M ≫
      (α_ w.dual M w.dual).inv ≫
      tensorHom e_M (𝟙 w.dual) ≫
      (λ_ w.dual).hom = 𝟙 w.dual

def isExactFunctor {C : Type} [Category.{0} C] (F : C ⥤ C) : Prop :=
  Nonempty (Limits.PreservesFiniteLimits F) ∧ Nonempty (Limits.PreservesFiniteColimits F)

def claim_1 : Prop :=
  ∀ {C : Type} [Category.{0} C] [MonoidalCategory C] [Abelian C] [Linear Complex C] (M : C),
    isRigid M → isExactFunctor (tensorLeft M) ∧ isExactFunctor (tensorRight M)

end Audit.A3236s1
