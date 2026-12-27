import Audit.A9797
import Audit.A9797s4
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10078

open Audit.A9797 Audit.A9797s4

theorem ordBridge {A B Z : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder Z]
    (i : A → Z) (j : B → Z) : sumModel true i j ↔ isOrdinal i j := by
  constructor
  · rintro ⟨hi,hj,low,high,cov⟩
    exact ⟨⟨hi,hj,cov⟩,fun a b => lt_of_le_not_ge (low a b)
      (fun h => Bool.noConfusion ((high b a).mp h).1)⟩
  · rintro ⟨⟨hi,hj,cov⟩,link⟩
    refine ⟨hi,hj,fun a b => (link a b).le,fun b a => ?_,cov⟩
    exact ⟨fun h => ((link a b).not_ge h).elim,fun h => Bool.noConfusion h.1⟩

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

theorem modelExists (X Y : Type) [CompleteLattice X] [CompleteLattice Y] (k : Bool) :
    sumModel k (inL (Y:=Y) k) (inR (X:=X) k) := by
  have bot : false ≤ k := by cases k <;> decide
  refine ⟨fun x y => ⟨fun h => h.1,fun h => ⟨h,le_rfl,le_rfl⟩⟩,
    fun x y => ⟨fun h => h.2.2,fun h => ⟨le_rfl,le_rfl,h⟩⟩,
    fun _ _ => ⟨le_top,bot,bot_le⟩,fun y x => ?_,?_⟩
  · constructor
    · intro h
      exact ⟨le_antisymm h.2.1 bot,le_antisymm h.2.2 bot_le,le_antisymm le_top h.1⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨le_rfl,le_rfl,le_rfl⟩
  · rintro ⟨⟨x,k',y⟩,h⟩
    change (k' = false ∧ y = ⊥) ∨ (x = ⊤ ∧ k' = k) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨y,rfl⟩

theorem solution : Audit.A9797.claim_4 ↔ Audit.A9797s4.claim_1 := by
  constructor
  · intro h X Y _ _ _ _ Z _ i j g S
    rcases g with o | g
    · exact ((h X Y true).2 Z i j ((ordBridge i j).mpr o) S).symm
    · exact ((h X Y false).2 Z i j ((gluedBridge i j).mpr g) S).symm
  · intro h X Y _ _ _ _ k
    refine ⟨modelExists X Y k,fun Z _ i j g S => ?_⟩
    apply And.symm
    apply h X Y Z i j
    cases k with
    | false => exact Or.inr ((gluedBridge i j).mp g)
    | true => exact Or.inl ((ordBridge i j).mp g)

end Sub.S10078
