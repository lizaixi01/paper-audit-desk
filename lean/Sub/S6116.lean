import Audit.A4033
import Audit.A4033s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6116

open Audit.A4033 Audit.A4033s21

theorem solution : Audit.A4033.claim_21 ↔ Audit.A4033s21.claim_1 := by
  have same (n : ℕ) : (triples n).image modified = (modelK n).image (hmMap 3) := by
    change (triples n).image modified = (triples n).image (hmMap 3)
    refine Finset.image_congr ?_
    intro t ht
    have ct : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    have hk : endIndex t = lastHalf t := by
      unfold endIndex
      apply le_antisymm
      · apply Finset.sup_le
        intro i hi
        exact last_ge (A := t) (le_of_eq (Finset.mem_filter.mp hi).2.symm)
      · have he : lastHalf t ∈ (Finset.range 4).filter
            (fun i => (t ∩ Finset.Icc 1 (2 * i)).card = i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := last_bound t; omega), last_half t⟩
        exact Finset.le_sup (f := id) he
    unfold modified hmMap starMap flipHalf
    rw [hk]
    by_cases h : t = Finset.Icc 2 4
    · subst t
      rw [ite_eq_left rfl, ite_eq_left (show Finset.Icc 2 4 = specialC 3 from rfl)]
    · rw [ite_eq_right h, ite_eq_right (show t ≠ specialC 3 from h)]
      simp only [Finset.symmDiff_def, initialN]
  constructor
  · intro h n hn
    rw [same]
    exact h n hn
  · intro h n hn
    rw [← same]
    exact h n hn

end Sub.S6116
