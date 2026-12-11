import Mathlib
import Audit.A1724

set_option autoImplicit false

namespace Sub.S1724h2

theorem solution : ¬ Audit.A1724.claim_2 := by
  intro h
  have hsimple : Audit.A1724.spectralSimple (fun u v : Fin 3 => decide (u ≠ v)) = true := by
    decide
  have hconn : Audit.A1724.spectralConnected (fun u v : Fin 3 => decide (u ≠ v)) = true := by
    decide
  have hclique : Audit.A1724.spectralCliqueNumber (fun u v : Fin 3 => decide (u ≠ v)) = 3 := by
    decide
  have hfr : List.finRange 3 = [0, 1, 2] := by
    decide
  have hmax : Audit.A1724.signlessMax (fun u v : Fin 3 => decide (u ≠ v)) 4 := by
    refine ⟨?_, ?_⟩
    · intro x
      have h1 : Audit.A1724.signlessForm (fun u v : Fin 3 => decide (u ≠ v)) x =
          (x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2 := by
        simp [Audit.A1724.signlessForm, hfr] <;> ring
      have h2 : Audit.A1724.signlessNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        simp [Audit.A1724.signlessNormSq, hfr] <;> ring
      rw [h1, h2]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · simp [Audit.A1724.signlessNormSq, hfr] <;> norm_num
      · simp [Audit.A1724.signlessForm, Audit.A1724.signlessNormSq, hfr] <;> norm_num
  have hbound := h 3 (fun u v : Fin 3 => decide (u ≠ v)) 3 4 hsimple hconn hclique (by norm_num) hmax
  have hsqrt : (3 : ℝ) < Real.sqrt 17 := by
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  try dsimp only at hbound
  try push_cast at hbound
  norm_num at hbound <;> linarith [hsqrt]

end Sub.S1724h2
