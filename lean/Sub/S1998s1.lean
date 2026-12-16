import Mathlib
import Audit.A1998
import Audit.A1998s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1998s1

theorem solution : Audit.A1998.claim_1 ↔ Audit.A1998s1.claim_1 := by
  constructor
  · intro hA
    have hA1 : Audit.A1998.hamming Audit.A1998.penultimateE Audit.A1998.lastPrintedE = 1 := hA
    have hHam : Audit.A1998.hamming Audit.A1998.penultimateE Audit.A1998.lastPrintedE = 2 := rfl
    rw [hHam] at hA1
    cases hA1
  · intro hB
    obtain ⟨δ, hδ⟩ := hB 1 1 0 (by norm_num) (by norm_num)
    have dneg : (Audit.A1998s1.constructionELastAppendedRowAsPrinted 1 1 0 - Audit.A1998s1.constructionEAppendedRow 1 1 0 (1 + 0)) (-2) = 1 := by decide
    have done : (Audit.A1998s1.constructionELastAppendedRowAsPrinted 1 1 0 - Audit.A1998s1.constructionEAppendedRow 1 1 0 (1 + 0)) 1 = 1 := by decide
    have hδneg : δ = -2 := by
      rcases hδ with hδ | hδ
      · by_cases hd : (-2 : ℤ) = δ
        · exact hd.symm
        · have e := congrFun hδ (-2)
          rw [dneg] at e
          simp [Audit.A1998s1.unitVec, Pi.single_apply, hd] at e
      · by_cases hd : (-2 : ℤ) = δ
        · exact hd.symm
        · have e := congrFun hδ (-2)
          rw [dneg] at e
          simp [Audit.A1998s1.unitVec, Pi.single_apply, Pi.neg_apply, hd] at e
    have hδone : δ = 1 := by
      rcases hδ with hδ | hδ
      · by_cases hd : (1 : ℤ) = δ
        · exact hd.symm
        · have e := congrFun hδ 1
          rw [done] at e
          simp [Audit.A1998s1.unitVec, Pi.single_apply, hd] at e
      · by_cases hd : (1 : ℤ) = δ
        · exact hd.symm
        · have e := congrFun hδ 1
          rw [done] at e
          simp [Audit.A1998s1.unitVec, Pi.single_apply, Pi.neg_apply, hd] at e
    show Audit.A1998.hamming Audit.A1998.penultimateE Audit.A1998.lastPrintedE = 1
    omega

end Sub.S1998s1
