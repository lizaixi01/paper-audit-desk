import Audit.A9820
import Audit.A9820s2
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10032

open Audit.A9820 Audit.A9820s2

theorem twoFormulas {L : Type} [Lattice L] [BoundedOrder L] (a b : L) :
    printedT a b = eqTen a b := by
  funext x y
  have sx : x < b ↔ x ≤ b ∧ ¬ b ≤ x := lt_iff_le_not_ge
  have sy : y < b ↔ y ≤ b ∧ ¬ b ≤ y := lt_iff_le_not_ge
  unfold printedT eqTen
  dsimp only
  split_ifs <;> first | rfl | (exfalso; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio,sx,sy] at *; tauto)

theorem leCell (x y : Dot fig4) : x ≤ y ↔ meetF x.id y.id = x.id := by
  rw [← inf_eq_left]
  exact dot_inj.eq_iff.symm

theorem neqCell (x y : Dot fig4) : x ≠ y ↔ x.id ≠ y.id :=
  not_congr dot_inj.eq_iff.symm

theorem from_ten (x y : Dot fig4) :
    (eqTen ⟨6⟩ ⟨8⟩ x y).id = fromTen x.id y.id := by
  simp only [eqTen, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio, lt_iff_le_and_ne,
    leCell, neqCell, fromTen, apply_ite Dot.id]
  rfl

theorem solution : Audit.A9820.claim_2 ↔ Audit.A9820s2.claim_1 := by
  constructor
  · rintro ⟨he,_,⟨unit,zero,mono,comm⟩,j⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x y
      exact (congrArg (fun T : Bin (Dot fig4) => (T ⟨x⟩ ⟨y⟩).id) he.symm).trans (from_ten ⟨x⟩ ⟨y⟩)
    · intro x
      exact ⟨congrArg Dot.id (unit ⟨x⟩),congrArg Dot.id (zero ⟨x⟩)⟩
    · intro x y
      exact congrArg Dot.id (comm ⟨x⟩ ⟨y⟩)
    · intro x y z h
      exact (leCell _ _).mp (mono ⟨x⟩ ((leCell ⟨y⟩ ⟨z⟩).mpr h))
    · intro x y z
      exact congrArg Dot.id (j ⟨x⟩ ⟨y⟩ ⟨z⟩)
  · rintro ⟨cell,unit,comm,mono,j⟩
    have he : eqTen (L := Dot fig4) ⟨6⟩ ⟨8⟩ = tableT := by
      funext x y
      exact dot_inj ((from_ten x y).trans (cell x.id y.id).symm)
    refine ⟨he, (twoFormulas _ _).trans he, ⟨?_,?_,?_,?_⟩, ?_⟩
    · exact fun x => dot_inj (unit x.id).1
    · exact fun x => dot_inj (unit x.id).2
    · intro x y z hyz
      exact (leCell _ _).mpr (mono x.id y.id z.id ((leCell y z).mp hyz))
    · exact fun x y => dot_inj (comm x.id y.id)
    · exact fun x y z => dot_inj (j x.id y.id z.id)

end Sub.S10032
