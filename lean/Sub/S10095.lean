import Audit.A9797
import Audit.A9797s7
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10095

open Audit.A9797 Audit.A9797s7

theorem gluedBridge {A B Z : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder Z]
    (i : A → Z) (j : B → Z) : sumModel false i j ↔ isGlued i j := by
  constructor
  · rintro ⟨hi,hj,low,high,cov⟩
    exact ⟨⟨hi,hj,cov⟩,le_antisymm (low _ _) ((high _ _).mpr ⟨rfl,rfl,rfl⟩)⟩
  · rintro ⟨⟨hi,hj,cov⟩,link⟩
    have lt : ∀ a, i a ≤ i ⊤ := fun a => (hi _ _).mpr le_top
    have gt : ∀ b, j ⊥ ≤ j b := fun b => (hj _ _).mpr bot_le
    refine ⟨hi,hj,fun a b => (lt a).trans (link.le.trans (gt b)),fun b a => ?_,cov⟩
    constructor
    · intro h
      exact ⟨rfl,le_antisymm ((hj _ _).mp (h.trans ((lt a).trans link.le))) bot_le,
        le_antisymm le_top ((hi _ _).mp (link.le.trans ((gt b).trans h)))⟩
    · rintro ⟨_,rfl,rfl⟩
      exact link.ge

theorem targetNontriv {A Z : Type} [CompleteLattice A] [Nontrivial A] [PartialOrder Z]
    {i : A → Z} (hi : ∀ x y, i x ≤ i y ↔ x ≤ y) : Nontrivial Z := by
  exact ⟨i ⊤, i ⊥,fun h => top_ne_bot (le_antisymm ((hi ⊤ ⊥).mp h.le) bot_le)⟩

theorem distBridge (L : Type) [Lattice L] [OrderTop L] : oneDist L ↔ oneLaw L := by
  constructor
  · intro h c a b hab
    rw [hab, inf_top_eq]
    exact h a b hab c
  · intro h a b hab c
    have h' := h c a b hab
    rwa [hab, inf_top_eq] at h'

theorem solution : Audit.A9797.claim_7 ↔ Audit.A9797s7.claim_1 := by
  constructor
  · intro h X Y _ _ _ _ Z _ i j g
    letI : Nontrivial Z := targetNontriv g.1.1
    exact (distBridge Z).symm.trans ((h X Y Z i j ((gluedBridge i j).mpr g)).trans (distBridge Y))
  · intro h X Y Z _ _ _ _ _ _ i j g
    exact (distBridge Z).trans ((h X Y Z i j ((gluedBridge i j).mp g)).trans (distBridge Y).symm)

end Sub.S10095
