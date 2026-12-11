import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2188

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem solution : ¬ Audit.A1633.claim_19 := by
  intro h
  have hqc0 : Audit.A1633.quadChar (0 : ZMod 7) = 0 := by
    unfold Audit.A1633.quadChar
    rw [if_pos rfl]
  have hqc1 : Audit.A1633.quadChar (1 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (1 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (1 : ZMod 7) from ⟨1, by decide⟩)]
  have hqc2 : Audit.A1633.quadChar (2 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (2 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (2 : ZMod 7) from ⟨3, by decide⟩)]
  have hqc4 : Audit.A1633.quadChar (4 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (4 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (4 : ZMod 7) from ⟨2, by decide⟩)]
  have hns3 : ¬ IsSquare (3 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 3 := by decide
    exact hall r hr.symm
  have hqc3 : Audit.A1633.quadChar (3 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (3 : ZMod 7) ≠ 0 by decide), if_neg hns3]
  have hns5 : ¬ IsSquare (5 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 5 := by decide
    exact hall r hr.symm
  have hqc5 : Audit.A1633.quadChar (5 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (5 : ZMod 7) ≠ 0 by decide), if_neg hns5]
  have hns6 : ¬ IsSquare (6 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 6 := by decide
    exact hall r hr.symm
  have hqc6 : Audit.A1633.quadChar (6 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (6 : ZMod 7) ≠ 0 by decide), if_neg hns6]
  have huniv : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hall : ∀ w : ZMod 7, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by decide
    exact hall x
  have hu : (3 : ZMod 7) ∈ Audit.A1633.setU1 (ZMod 7) := by
    simp only [Audit.A1633.setU1, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (3 : ZMod 7) + 1 = 4 by decide, show (3 : ZMod 7) - 1 = 2 by decide, hqc4, hqc2]
  have ht1 : Audit.A1633.countT1 (3 : ZMod 7) = 0 := by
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
    · rw [show ((3 : ZMod 7) + 1) * 1 = 4 by decide, hqc4] at hc1
      norm_num at hc1
    · rw [show ((3 : ZMod 7) + 1) * 2 = 1 by decide, hqc1] at hc1
      norm_num at hc1
    · rw [show (3 : ZMod 7) ^ 2 - 4 * ((3 : ZMod 7) + 1) * 3 = 3 by decide, hqc3] at hc2
      norm_num at hc2
    · rw [show ((3 : ZMod 7) + 1) * 4 = 2 by decide, hqc2] at hc1
      norm_num at hc1
    · rw [show (5 : ZMod 7) ^ 2 - 4 * 5 + 4 * (3 : ZMod 7) ^ 2 = 6 by decide, hqc6] at hc3
      norm_num at hc3
    · rw [show (6 : ZMod 7) ^ 2 - 4 * ((3 : ZMod 7) + 1) * 6 = 3 by decide, hqc3] at hc2
      norm_num at hc2
  have tgamma00 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 1 := by
    rw [show (((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 4 by decide]
    exact hqc4
  have tgamma01 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 6 by decide]
    exact hqc6
  have tgamma02 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 0 := by
    rw [show (((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 0 by decide]
    exact hqc0
  have tgamma03 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 3 by decide]
    exact hqc3
  have tgamma04 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 1 := by
    rw [show (((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 4 by decide]
    exact hqc4
  have tgamma05 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 6 by decide]
    exact hqc6
  have tgamma06 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 2 + 4 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1)) = 5 by decide]
    exact hqc5
  have hggamma0 : Audit.A1633.gamma0 (3 : ZMod 7) = -2 := by
    unfold Audit.A1633.gamma0
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [tgamma00, tgamma01, tgamma02, tgamma03, tgamma04, tgamma05, tgamma06]
    norm_num
  have tgamma10 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (0 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (0 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (0 : ZMod 7)) = 0 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (0 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (0 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (0 : ZMod 7)) = 0 by decide]
    exact hqc0
  have tgamma11 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (1 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (1 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (1 : ZMod 7)) = 1 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (1 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (1 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (1 : ZMod 7)) = 2 by decide]
    exact hqc2
  have tgamma12 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (2 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (2 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (2 : ZMod 7)) = 1 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (2 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (2 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (2 : ZMod 7)) = 4 by decide]
    exact hqc4
  have tgamma13 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (3 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (3 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (3 : ZMod 7)) = 1 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (3 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (3 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (3 : ZMod 7)) = 4 by decide]
    exact hqc4
  have tgamma14 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (4 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (4 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (4 : ZMod 7)) = 0 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (4 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (4 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (4 : ZMod 7)) = 0 by decide]
    exact hqc0
  have tgamma15 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (5 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (5 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (5 : ZMod 7)) = 1 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (5 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (5 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (5 : ZMod 7)) = 4 by decide]
    exact hqc4
  have tgamma16 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) ^ 2 * (6 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (6 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (6 : ZMod 7)) = 0 := by
    rw [show (((3 : ZMod 7) + 1) ^ 2 * (6 : ZMod 7) ^ 3 + ((3 : ZMod 7) ^ 2 - 2 * (3 : ZMod 7) - 2) * (6 : ZMod 7) ^ 2 + (1 - (3 : ZMod 7) ^ 2) * (6 : ZMod 7)) = 0 by decide]
    exact hqc0
  have hggamma1 : Audit.A1633.gamma1 (3 : ZMod 7) = 4 := by
    unfold Audit.A1633.gamma1
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [tgamma10, tgamma11, tgamma12, tgamma13, tgamma14, tgamma15, tgamma16]
    norm_num
  have tgamma20 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (0 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (0 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (0 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 6 by decide]
    exact hqc6
  have tgamma21 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (1 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 1 := by
    rw [show (((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (1 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (1 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 1 by decide]
    exact hqc1
  have tgamma22 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (2 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 0 := by
    rw [show (((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (2 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (2 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 0 by decide]
    exact hqc0
  have tgamma23 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (3 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (3 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (3 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 6 by decide]
    exact hqc6
  have tgamma24 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (4 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 1 := by
    rw [show (((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (4 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (4 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 1 by decide]
    exact hqc1
  have tgamma25 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (5 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 1 := by
    rw [show (((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (5 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (5 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 2 by decide]
    exact hqc2
  have tgamma26 : Audit.A1633.quadChar (((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (6 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = -1 := by
    rw [show (((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 3 - 4 * ((3 : ZMod 7) + 2) * ((3 : ZMod 7) + 1) * (6 : ZMod 7) ^ 2 + 4 * ((3 : ZMod 7) + 2) ^ 2 * ((3 : ZMod 7) + 1) * (6 : ZMod 7) - 16 * (3 : ZMod 7) ^ 2 * ((3 : ZMod 7) + 1) ^ 2) = 5 by decide]
    exact hqc5
  have hggamma2 : Audit.A1633.gamma2 (3 : ZMod 7) = 0 := by
    unfold Audit.A1633.gamma2
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [tgamma20, tgamma21, tgamma22, tgamma23, tgamma24, tgamma25, tgamma26]
    norm_num
  have hspec := h (ZMod 7) 7 1 (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) 3 hu
  have heq := hspec.2
  rw [ht1, hggamma0, hggamma1, hggamma2] at heq
  norm_num at heq

end Sub.S2188
