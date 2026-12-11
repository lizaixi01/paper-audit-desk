import Mathlib
import Audit.A1728

set_option autoImplicit false

namespace Sub.S1728h1

theorem solution : ¬ Audit.A1728.claim_1 := by
  intro h
  have hsymm : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    simp [Matrix.IsSymm]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hspec := h 2 0 0 1 hsymm hne
  have hzero : Audit.A1728.matrixSwapDifference (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp [Audit.A1728.matrixSwapDifference]
  have hrank := hspec.1
  rw [hzero, Matrix.rank_zero] at hrank
  norm_num at hrank

end Sub.S1728h1
