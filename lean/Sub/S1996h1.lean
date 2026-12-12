import Mathlib
import Audit.A1996

set_option autoImplicit false

namespace Sub.S1996h1

theorem solution : ¬ Audit.A1996.claim_1 := by
  intro h
  have hw : (fun _ : Fin 2 => (1 : ℝ)) ≠ 0 := by
    intro hw0
    have h0 := congrFun hw0 (0 : Fin 2)
    simp at h0
  have hmat : Audit.A1996.weighted 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Audit.A1996.weighted, Audit.A1996.degreeTwoVertex,
        Audit.A1996.adjacencyTwoVertex, Matrix.one_apply] <;> norm_num
  have heig : Audit.A1996.eigenvalue (Audit.A1996.weighted 1) 1 := by
    unfold Audit.A1996.eigenvalue
    refine ⟨fun _ : Fin 2 => (1 : ℝ), hw, ?_⟩
    simp [hmat]
  have hlt := h 1 (by norm_num) (by norm_num) 1 heig
  have hs : Real.sqrt ((1 : ℝ) - 1) = 0 := by simp
  rw [hs] at hlt
  norm_num at hlt

end Sub.S1996h1
