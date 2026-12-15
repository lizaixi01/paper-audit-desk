import Mathlib
import Audit.A1996
import Audit.A1996s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1996s1

theorem solution : Audit.A1996.claim_1 ↔ Audit.A1996s1.claim_1 := by
  have hmat : Audit.A1996.weighted 1 = Audit.A1996s1.k2AlphaMatrix 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Audit.A1996.weighted, Audit.A1996.degreeTwoVertex,
        Audit.A1996.adjacencyTwoVertex, Audit.A1996s1.k2AlphaMatrix,
        Audit.A1996s1.k2DegMatrix, Audit.A1996s1.k2AdjMatrix, Matrix.diagonal]
  have hid : Audit.A1996.weighted 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Audit.A1996.weighted, Audit.A1996.degreeTwoVertex,
        Audit.A1996.adjacencyTwoVertex]
  constructor
  · intro hA lam hlam
    obtain ⟨w, hw0, hw⟩ := hlam
    have heig : Audit.A1996.eigenvalue (Audit.A1996.weighted 1) lam := by
      refine ⟨w, hw0, ?_⟩
      rw [hmat, hw]
      funext i
      simp [Pi.smul_apply, smul_eq_mul]
    have hbound := hA 1 zero_le_one le_rfl lam heig
    simpa using hbound
  · intro hS a ha0 ha1 x hx
    have heig1 : Audit.A1996s1.isRealEigenvalue (Audit.A1996s1.k2AlphaMatrix 1) 1 := by
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro hzero
        have h00 := congrFun hzero 0
        simp at h00
      · rw [← hmat, hid, Matrix.one_mulVec]
        funext i
        simp [Pi.smul_apply, smul_eq_mul]
    have h1 := hS 1 heig1
    have h2 : (1 : ℝ) < 1 := by simpa using h1
    linarith

end Sub.S1996s1
