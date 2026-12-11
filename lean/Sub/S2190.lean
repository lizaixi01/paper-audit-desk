import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2190

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem solution : ¬ Audit.A1633.claim_12 := by
  intro h
  have hqc0 : Audit.A1633.quadChar (0 : ZMod 7) = 0 := by
    unfold Audit.A1633.quadChar
    rw [if_pos rfl]
  have hqc1 : Audit.A1633.quadChar (1 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (1 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (1 : ZMod 7) from ⟨1, by decide⟩)]
  have hns3 : ¬ IsSquare (3 : ZMod 7) := by
    intro hr
    obtain ⟨r, hr⟩ := hr
    have hall : ∀ r : ZMod 7, r * r ≠ 3 := by decide
    exact hall r hr.symm
  have hqc3 : Audit.A1633.quadChar (3 : ZMod 7) = -1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (3 : ZMod 7) ≠ 0 by decide), if_neg hns3]
  have hqc4 : Audit.A1633.quadChar (4 : ZMod 7) = 1 := by
    unfold Audit.A1633.quadChar
    rw [if_neg (show (4 : ZMod 7) ≠ 0 by decide), if_pos (show IsSquare (4 : ZMod 7) from ⟨2, by decide⟩)]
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
  have tg0 : Audit.A1633.quadChar ((0 : ZMod 7) * ((0 : ZMod 7) + 1) * ((0 : ZMod 7) + 4)) = 0 := by
    rw [show ((0 : ZMod 7) * ((0 : ZMod 7) + 1) * ((0 : ZMod 7) + 4)) = 0 by decide]
    exact hqc0
  have tg1 : Audit.A1633.quadChar ((1 : ZMod 7) * ((1 : ZMod 7) + 1) * ((1 : ZMod 7) + 4)) = -1 := by
    rw [show ((1 : ZMod 7) * ((1 : ZMod 7) + 1) * ((1 : ZMod 7) + 4)) = 3 by decide]
    exact hqc3
  have tg2 : Audit.A1633.quadChar ((2 : ZMod 7) * ((2 : ZMod 7) + 1) * ((2 : ZMod 7) + 4)) = 1 := by
    rw [show ((2 : ZMod 7) * ((2 : ZMod 7) + 1) * ((2 : ZMod 7) + 4)) = 1 by decide]
    exact hqc1
  have tg3 : Audit.A1633.quadChar ((3 : ZMod 7) * ((3 : ZMod 7) + 1) * ((3 : ZMod 7) + 4)) = 0 := by
    rw [show ((3 : ZMod 7) * ((3 : ZMod 7) + 1) * ((3 : ZMod 7) + 4)) = 0 by decide]
    exact hqc0
  have tg4 : Audit.A1633.quadChar ((4 : ZMod 7) * ((4 : ZMod 7) + 1) * ((4 : ZMod 7) + 4)) = -1 := by
    rw [show ((4 : ZMod 7) * ((4 : ZMod 7) + 1) * ((4 : ZMod 7) + 4)) = 6 by decide]
    exact hqc6
  have tg5 : Audit.A1633.quadChar ((5 : ZMod 7) * ((5 : ZMod 7) + 1) * ((5 : ZMod 7) + 4)) = 1 := by
    rw [show ((5 : ZMod 7) * ((5 : ZMod 7) + 1) * ((5 : ZMod 7) + 4)) = 4 by decide]
    exact hqc4
  have tg6 : Audit.A1633.quadChar ((6 : ZMod 7) * ((6 : ZMod 7) + 1) * ((6 : ZMod 7) + 4)) = 0 := by
    rw [show ((6 : ZMod 7) * ((6 : ZMod 7) + 1) * ((6 : ZMod 7) + 4)) = 0 by decide]
    exact hqc0
  have hgamma : Audit.A1633.gammaProp1 (ZMod 7) = 0 := by
    unfold Audit.A1633.gammaProp1
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [tg0, tg1, tg2, tg3, tg4, tg5, tg6]
    norm_num
  have hd11 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 1 1 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 1) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 1 := by decide
    exact hall x hx
  have hd15 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 1 5 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 1) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 5 := by decide
    exact hall x hx
  have hd24 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 2 4 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 2) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 4 := by decide
    exact hall x hx
  have hd26 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 2 6 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 2) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 6 := by decide
    exact hall x hx
  have hd34 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 3 4 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 3) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 4 := by decide
    exact hall x hx
  have hd35 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 3 5 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 3) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 5 := by decide
    exact hall x hx
  have hd42 : Audit.A1633.diffCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 4 2 = 0 := by
    unfold Audit.A1633.diffCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hall : ∀ w : ZMod 7, Audit.A1633.genNessHelleseth (1 : ZMod 7) (w + 4) - Audit.A1633.genNessHelleseth (1 : ZMod 7) w ≠ 2 := by decide
    exact hall x hx
  have hge : 7 ≤ Audit.A1633.diffSpecCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 0 := by
    have hS : ({(1, 1), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (4, 2)} : Finset (ZMod 7 × ZMod 7)).card = 7 := by decide
    unfold Audit.A1633.diffSpecCount
    refine (le_of_eq hS.symm).trans ?_
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd11⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd15⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd24⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd26⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd34⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd35⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨by decide, hd42⟩
  have hspec := h (ZMod 7) 7 1 (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num)
  have h0 := hspec.2.2.2.1
  rw [hgamma] at h0
  norm_num at h0
  have hgeQ : (7 : ℚ) ≤ (Audit.A1633.diffSpecCount (Audit.A1633.genNessHelleseth (1 : ZMod 7)) 0 : ℚ) := by exact_mod_cast hge
  rw [h0] at hgeQ
  norm_num at hgeQ

end Sub.S2190
