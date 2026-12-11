import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S1951

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem solution : ¬ Audit.A1633.claim_21 := by
  intro h
  have hns3 : ¬ IsSquare (3 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 3 := by decide
    exact hall r hr.symm
  have hns5 : ¬ IsSquare (5 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 5 := by decide
    exact hall r hr.symm
  have hns6 : ¬ IsSquare (6 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 6 := by decide
    exact hall r hr.symm
  have hqc1 : Audit.A1633.quadChar (1 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (1 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (1 : ZMod 7) from ⟨1, by decide⟩)]
  have hqc2 : Audit.A1633.quadChar (2 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (2 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (2 : ZMod 7) from ⟨3, by decide⟩)]
  have hqc3 : Audit.A1633.quadChar (3 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (3 : ZMod 7) ≠ 0 by decide), if_neg hns3]
  have hqc5 : Audit.A1633.quadChar (5 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (5 : ZMod 7) ≠ 0 by decide), if_neg hns5]
  have hqc6 : Audit.A1633.quadChar (6 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (6 : ZMod 7) ≠ 0 by decide), if_neg hns6]
  have hu10 : (4 : ZMod 7) ∈ Audit.A1633.setU10 (ZMod 7) := by
    simp only [Audit.A1633.setU10, Finset.mem_filter, Finset.mem_univ, true_and]
    have e1 : (4 : ZMod 7) + 1 = 5 := by decide
    have e2 : (4 : ZMod 7) - 1 = 3 := by decide
    have e3 : 5 * (4 : ZMod 7) + 3 = 2 := by decide
    rw [e1, e2, e3, hqc5, hqc3, hqc2]
    norm_num
  have hEq : (@Max.max (Finset (ZMod 7)) (@Finset.instMax (ZMod 7) fun a b => Classical.propDecidable (a = b)) (Audit.A1633.setU10 (ZMod 7)) (Audit.A1633.setU11 (ZMod 7))) = Audit.A1633.setU10 (ZMod 7) ∪ Audit.A1633.setU11 (ZMod 7) := by
    ext x
    simp only [Finset.mem_union]
  have hu : (4 : ZMod 7) ∈ (@Max.max (Finset (ZMod 7)) (@Finset.instMax (ZMod 7) fun a b => Classical.propDecidable (a = b)) (Audit.A1633.setU10 (ZMod 7)) (Audit.A1633.setU11 (ZMod 7))) := by
    rw [hEq]
    exact Finset.mem_union_left _ hu10
  have hspec := h (ZMod 7) 7 1 (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) 4 hu
  have ht1 : Audit.A1633.countT1 (4 : ZMod 7) = 0 := by
    unfold Audit.A1633.countT1
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hz0, hc1, hc2, hc3⟩ := hz
    have hzcases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by
      have hall : ∀ w : ZMod 7, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by decide
      exact hall z
    rcases hzcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz0 rfl
    · rw [show ((1 : ZMod 7) ^ 2 - 4 * 1 + 4 * (4 : ZMod 7) ^ 2) = 5 by decide, hqc5] at hc3
      norm_num at hc3
    · rw [show ((2 : ZMod 7) ^ 2 - 4 * ((4 : ZMod 7) + 1) * 2) = 6 by decide, hqc6] at hc2
      norm_num at hc2
    · rw [show ((4 : ZMod 7) + 1) * 3 = 1 by decide, hqc1] at hc1
      norm_num at hc1
    · rw [show ((4 : ZMod 7) ^ 2 - 4 * ((4 : ZMod 7) + 1) * 4) = 6 by decide, hqc6] at hc2
      norm_num at hc2
    · rw [show ((5 : ZMod 7) ^ 2 - 4 * 5 + 4 * (4 : ZMod 7) ^ 2) = 6 by decide, hqc6] at hc3
      norm_num at hc3
    · rw [show ((6 : ZMod 7) ^ 2 - 4 * 6 + 4 * (4 : ZMod 7) ^ 2) = 6 by decide, hqc6] at hc3
      norm_num at hc3
  have ht2 : Audit.A1633.countT2 (4 : ZMod 7) = 0 := by
    unfold Audit.A1633.countT2
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hz0, hc1, hc2, hc3⟩ := hz
    have hzcases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by
      have hall : ∀ w : ZMod 7, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by decide
      exact hall z
    rcases hzcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz0 rfl
    · rw [show ((4 : ZMod 7) + 1) * 1 = 5 by decide, hqc5] at hc1
      norm_num at hc1
    · rw [show ((4 : ZMod 7) + 1) * 2 = 3 by decide, hqc3] at hc1
      norm_num at hc1
    · rw [show ((3 : ZMod 7) ^ 2 + 4 * ((4 : ZMod 7) - 1) * 3) = 3 by decide, hqc3] at hc2
      norm_num at hc2
    · rw [show ((4 : ZMod 7) + 1) * 4 = 6 by decide, hqc6] at hc1
      norm_num at hc1
    · rw [show ((5 : ZMod 7) ^ 2 - 4 * 5 + 4 * (4 : ZMod 7) ^ 2) = 6 by decide, hqc6] at hc3
      norm_num at hc3
    · rw [show ((6 : ZMod 7) ^ 2 + 4 * ((4 : ZMod 7) - 1) * 6) = 3 by decide, hqc3] at hc2
      norm_num at hc2
  have ht : Audit.A1633.countT (4 : ZMod 7) = 0 := by
    simp [Audit.A1633.countT, ht1, ht2]
  have hdiff : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (4 : ZMod 7)) 1 3 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (4 : ZMod 7) (w + 1) - Audit.A1633.genNessHelleseth (4 : ZMod 7) w ≠ 3 := by decide
    exact hall x hx
  have hpos : 0 < Audit.A1633.diffSpecCount (Audit.A1633.genNessHelleseth (4 : ZMod 7)) 0 := by
    unfold Audit.A1633.diffSpecCount
    apply Finset.card_pos.mpr
    refine ⟨(1, 3), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨by decide, hdiff⟩
  have hspec0 := hspec.2.1
  rw [ht] at hspec0
  simp at hspec0
  omega

end Sub.S1951
