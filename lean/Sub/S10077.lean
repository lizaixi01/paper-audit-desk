import Audit.A9797
import Audit.A9797s3
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10077

open Audit.A9797 Audit.A9797s3

theorem ordBridge {A B Z : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder Z]
    (i : A → Z) (j : B → Z) : sumModel true i j ↔ isOrdinal i j := by
  constructor
  · rintro ⟨hi,hj,low,high,cov⟩
    exact ⟨⟨hi,hj,cov⟩,fun a b => lt_of_le_not_ge (low a b)
      (fun h => Bool.noConfusion ((high b a).mp h).1)⟩
  · rintro ⟨⟨hi,hj,cov⟩,link⟩
    refine ⟨hi,hj,fun a b => (link a b).le,fun b a => ?_,cov⟩
    exact ⟨fun h => ((link a b).not_ge h).elim,fun h => Bool.noConfusion h.1⟩

theorem supportBridge (A : Type) [CompleteLattice A] : hasLC A ↔ supports A := by
  constructor
  · rintro ⟨T,⟨u,m,c,a⟩,l⟩
    exact ⟨T,⟨u,fun x _ _ t => m x t,c,a⟩,l⟩
  · rintro ⟨T,⟨u,m,c,a⟩,l⟩
    exact ⟨T,⟨u,fun x _ _ t => m x _ _ t,c,a⟩,l⟩

theorem targetNontriv {A Z : Type} [CompleteLattice A] [Nontrivial A] [PartialOrder Z]
    {i : A → Z} (hi : ∀ x y, i x ≤ i y ↔ x ≤ y) : Nontrivial Z := by
  exact ⟨i ⊤, i ⊥,fun h => top_ne_bot (le_antisymm ((hi ⊤ ⊥).mp h.le) bot_le)⟩

theorem solution : Audit.A9797.claim_3 ↔ Audit.A9797s3.claim_1 := by
  constructor
  · intro h X Y _ _ _ _ Z _ i j g
    letI : Nontrivial Z := targetNontriv g.1.1
    exact (supportBridge Z).symm.trans ((h X Y Z i j ((ordBridge i j).mpr g)).trans (supportBridge Y))
  · intro h X Y Z _ _ _ _ _ _ i j g
    exact (supportBridge Z).trans ((h X Y Z i j ((ordBridge i j).mp g)).trans (supportBridge Y).symm)

end Sub.S10077
