import Mathlib
import Audit.A3081
import Audit.A3081s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s21

theorem solution : Audit.A3081.claim_21 ↔ Audit.A3081s21.claim_1 := by
  constructor
  · intro h21 n r hr hn i hi j hj
    have h7 := h21 7 (by norm_num)
    have hmem : ({1, 4, 6} : Finset ℕ) ∈ (Audit.A3081.modelK 7).image (Audit.A3081.hmMap 3) := by
      apply Finset.mem_image.mpr
      exact ⟨{2, 3, 5}, by decide, by decide⟩
    have hnot : ({1, 4, 6} : Finset ℕ) ∉ Audit.A3081.modelK 7 := by decide
    rw [h7] at hmem
    have hcontra : False := hnot hmem
    cases hcontra
  · intro h1 n hn
    have h7 := h1 7 3 (by norm_num) (by norm_num) 5 (by decide) 1 (by decide)
    obtain ⟨Xp, hEq, h5, h1X⟩ := (h7.2.1 (by decide)).1
    have hXpMemShift : Xp ∈ Audit.A3081s21.shiftFam 5 1 (Audit.A3081s21.kFam 7) := by
      rw [hEq]
      simp [Audit.A3081s21.kFamOf]
    simp only [Audit.A3081s21.shiftFam, Finset.mem_image] at hXpMemShift
    obtain ⟨A, hA, hOut⟩ := hXpMemShift
    have hA3 : A.card = 3 ∧ A ⊆ Finset.Icc 1 7 := by
      simp only [Audit.A3081s21.kFam, Audit.A3081s21.kFamOf, Finset.mem_insert, Finset.mem_filter,
        Audit.A3081s21.binomFam, Finset.mem_powersetCard] at hA
      rcases hA with rfl | ⟨⟨hsub, hcard⟩, -⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨hcard, hsub⟩
    have hXpPow : Xp ∈ (Finset.Icc 1 7).powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      by_cases hcond : Audit.A3081s21.shiftSet 5 1 A ∈ Audit.A3081s21.kFam 7
      · rw [if_pos hcond] at hOut
        rw [← hOut]
        exact ⟨hA3.2, hA3.1⟩
      · rw [if_neg hcond] at hOut
        rw [← hOut]
        by_cases hmem : 5 ∈ A ∧ 1 ∉ A
        · have hsh : Audit.A3081s21.shiftSet 5 1 A = insert 1 (A.erase 5) := by
            simp [Audit.A3081s21.shiftSet, hmem]
          rw [hsh]
          constructor
          · exact Finset.insert_subset (by decide) ((Finset.erase_subset 5 A).trans hA3.2)
          · have h1not : (1 : ℕ) ∉ A.erase 5 := by
              simp [Finset.mem_erase, hmem.2]
            rw [Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem hmem.1, hA3.1]
        · have hsh : Audit.A3081s21.shiftSet 5 1 A = A := by
            simp [Audit.A3081s21.shiftSet, hmem]
          rw [hsh]
          exact ⟨hA3.2, hA3.1⟩
    have key : ∀ Xp ∈ (Finset.Icc 1 7).powersetCard 3,
        ¬ (Audit.A3081s21.shiftFam 5 1 (Audit.A3081s21.kFam 7) = Audit.A3081s21.kFamOf 7 Xp ∧
          (5 ∈ Xp ↔ 1 ∈ Audit.A3081s21.intervalNs 3) ∧
          (1 ∈ Xp ↔ 5 ∈ Audit.A3081s21.intervalNs 3)) := by decide
    have hcontra : False := key Xp hXpPow ⟨hEq, h5, h1X⟩
    cases hcontra

end Sub.S3081s21
