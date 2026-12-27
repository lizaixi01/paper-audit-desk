import Audit.A9797
import Audit.A9797s6
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10086

open Set Audit.A9797 Audit.A9797s6
variable {A B L : Type} [CompleteLattice A] [CompleteLattice B] [CompleteLattice L]

theorem toTri {T : Bin L} : tnorm T ↔ tri T := by
  constructor
  · rintro ⟨u,m,c,a⟩
    exact ⟨u,fun x _ _ h => m x h,c,a⟩
  · rintro ⟨u,m,c,a⟩
    exact ⟨u,fun x _ _ h => m x _ _ h,c,a⟩

theorem ordBridge {A B Z : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder Z]
    (i : A → Z) (j : B → Z) : sumModel true i j ↔ isOrdinal i j := by
  constructor
  · rintro ⟨hi,hj,low,high,cov⟩
    exact ⟨⟨hi,hj,cov⟩,fun a b => lt_of_le_not_ge (low a b)
      (fun h => Bool.noConfusion ((high b a).mp h).1)⟩
  · rintro ⟨⟨hi,hj,cov⟩,link⟩
    refine ⟨hi,hj,fun a b => (link a b).le,fun b a => ?_,cov⟩
    exact ⟨fun h => ((link a b).not_ge h).elim,fun h => Bool.noConfusion h.1⟩

theorem targetNontriv {A Z : Type} [CompleteLattice A] [Nontrivial A] [PartialOrder Z]
    {i : A → Z} (hi : ∀ x y, i x ≤ i y ↔ x ≤ y) : Nontrivial Z := by
  exact ⟨i ⊤, i ⊥,fun h => top_ne_bot (le_antisymm ((hi ⊤ ⊥).mp h.le) bot_le)⟩


theorem solution : Audit.A9797.claim_6 ↔ Audit.A9797s6.claim_1 := by
  constructor
  · intro h X Y _ _ _ _ Z _ i j g T t l
    letI : Nontrivial Z := targetNontriv g.1.1
    obtain ⟨V,u,c,p⟩ := h X Y Z i j ((ordBridge i j).mpr g) T (toTri.mpr t) l
    refine ⟨V,?_,?_,toTri.mp u,c⟩
    · rintro x y ⟨a,e⟩
      exact (p x y).1 ⟨a,e.symm⟩
    · intro x y z e
      have he := ((p x y).2 ⟨z,e⟩).trans e
      exact le_antisymm ((g.1.2.1 _ _).mp he.le) ((g.1.2.1 _ _).mp he.ge)
  · intro h X Y Z _ _ _ _ _ _ i j g T t l
    obtain ⟨V,f,k,u,c⟩ := h X Y Z i j ((ordBridge i j).mp g) T (toTri.mp t) l
    refine ⟨V,toTri.mpr u,c,fun x y => ⟨?_,?_⟩⟩
    · rintro ⟨a,e⟩
      exact f x y ⟨a,e.symm⟩
    · rintro ⟨z,e⟩
      exact (congrArg j (k x y z e)).trans e.symm

end Sub.S10086
