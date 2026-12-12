import Mathlib
import Audit.A1998
import Audit.A1998s1

set_option autoImplicit false

namespace Sub.S1998s1

theorem solution : Audit.A1998.claim_1 ↔ Audit.A1998s1.claim_1 := by
  have hL : ¬ Audit.A1998.claim_1 := by
    intro h
    have h2 : (2 : Nat) = 1 := h
    omega
  have hR : ¬ Audit.A1998s1.claim_1 := by
    intro h
    unfold Audit.A1998s1.claim_1 at h
    obtain ⟨δ, hlo, hhi, hor⟩ := h
    have hf : Audit.A1998s1.firstPrintedRow 1 0 = Audit.A1998s1.unitVec (-1) + Audit.A1998s1.unitVec 1 := by
      unfold Audit.A1998s1.firstPrintedRow
      have hI : Finset.Icc (1 : ℤ) (1 + 0) = {1} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_singleton]
        omega
      rw [hI]
      simp
    have hl : Audit.A1998s1.lastPrintedRow 1 0 = Audit.A1998s1.unitVec (-1) + Audit.A1998s1.unitVec (-2) := by
      unfold Audit.A1998s1.lastPrintedRow
      have hI2 : Finset.Icc (1 : ℤ) (1 + 0 + 1) = {1, 2} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hI0 : Finset.Icc (1 : ℤ) 0 = ∅ := by
        ext x
        simp
      rw [hI2, hI0]
      simp only [Finset.sum_empty, add_zero]
      rw [Finset.sum_pair (show (1 : ℤ) ≠ 2 by norm_num)]
    have eM : (Audit.A1998s1.lastPrintedRow 1 0 - Audit.A1998s1.firstPrintedRow 1 0) (-2) = 1 := by
      rw [hl, hf]
      simp only [Pi.sub_apply, Pi.add_apply, Audit.A1998s1.unitVec]; decide
    have eP : (Audit.A1998s1.lastPrintedRow 1 0 - Audit.A1998s1.firstPrintedRow 1 0) 1 = 1 := by
      rw [hl, hf]
      simp only [Pi.sub_apply, Pi.add_apply, Audit.A1998s1.unitVec]; decide
    rcases hor with heq | heq
    · have a1 : Audit.A1998s1.unitVec δ 1 = 1 := by
        have c := congrFun heq 1
        rw [eP] at c
        exact c.symm
      have a2 : Audit.A1998s1.unitVec δ (-2) = 1 := by
        have c := congrFun heq (-2)
        rw [eM] at c
        exact c.symm
      simp only [Audit.A1998s1.unitVec] at a1 a2
      by_cases h1 : (1 : ℤ) = δ
      · by_cases h2 : (-2 : ℤ) = δ
        · omega
        · simp [h2] at a2
      · simp [h1] at a1
    · have a1 : (-Audit.A1998s1.unitVec δ) 1 = 1 := by
        have c := congrFun heq 1
        rw [eP] at c
        exact c.symm
      have a2 : (-Audit.A1998s1.unitVec δ) (-2) = 1 := by
        have c := congrFun heq (-2)
        rw [eM] at c
        exact c.symm
      simp only [Pi.neg_apply, Audit.A1998s1.unitVec] at a1 a2
      by_cases h1 : (1 : ℤ) = δ
      · by_cases h2 : (-2 : ℤ) = δ
        · omega
        · simp [h2] at a2
      · simp [h1] at a1
  exact iff_of_false hL hR

end Sub.S1998s1
