import Mathlib
import Audit.A1996
import Audit.A1996s1

set_option autoImplicit false

namespace Sub.S1996s1

theorem solution : Audit.A1996.claim_1 ↔ Audit.A1996s1.claim_1 := by
  have hAw : Audit.A1996.weighted 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Audit.A1996.weighted, Audit.A1996.degreeTwoVertex, Audit.A1996.adjacencyTwoVertex] <;> norm_num
  have hA : Audit.A1996.eigenvalue (Audit.A1996.weighted 1) 1 := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · rw [hAw]
      funext i
      simp
  have hSw : Audit.A1996s1.k2AlphaMatrix 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Audit.A1996s1.k2AlphaMatrix, Audit.A1996s1.k2DegMatrix, Audit.A1996s1.k2AdjMatrix, Matrix.diagonal] <;> norm_num
  have hS : Audit.A1996s1.isRealEigenvalue (Audit.A1996s1.k2AlphaMatrix 1) 1 := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · rw [hSw]
      simp
  constructor
  · intro h
    unfold Audit.A1996.claim_1 at h
    have hfalse := h 1 (by norm_num) (by norm_num) 1 hA
    norm_num [Real.sqrt_zero] at hfalse
  · intro h
    unfold Audit.A1996s1.claim_1 at h
    have hfalse := h 1 hS
    norm_num [Real.sqrt_zero] at hfalse

end Sub.S1996s1
