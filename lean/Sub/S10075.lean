import Audit.A9797
import Audit.A9797s2
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10075

open Audit.A9797 Audit.A9797s2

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

theorem supportBridge (A : Type) [CompleteLattice A] : hasLC A ↔ supports A := by
  constructor
  · rintro ⟨T,⟨u,m,c,a⟩,l⟩
    exact ⟨T,⟨u,fun x _ _ t => m x t,c,a⟩,l⟩
  · rintro ⟨T,⟨u,m,c,a⟩,l⟩
    exact ⟨T,⟨u,fun x _ _ t => m x _ _ t,c,a⟩,l⟩

theorem targetNontriv {A Z : Type} [CompleteLattice A] [Nontrivial A] [PartialOrder Z]
    {i : A → Z} (hi : ∀ x y, i x ≤ i y ↔ x ≤ y) : Nontrivial Z := by
  exact ⟨i ⊤, i ⊥,fun h => top_ne_bot (le_antisymm ((hi ⊤ ⊥).mp h.le) bot_le)⟩

theorem solution : Audit.A9797.claim_2 ↔ Audit.A9797s2.claim_1 := by
  constructor
  · intro h X Y _ _ _ _ Z _ i j g x y
    letI : Nontrivial Z := targetNontriv g.1.1
    exact (supportBridge Z).mp (h X Y Z i j ((gluedBridge i j).mpr g)
      ((supportBridge X).mpr x) ((supportBridge Y).mpr y))
  · intro h X Y Z _ _ _ _ _ _ i j g x y
    exact (supportBridge Z).mpr (h X Y Z i j ((gluedBridge i j).mp g)
      ((supportBridge X).mp x) ((supportBridge Y).mp y))

end Sub.S10075
