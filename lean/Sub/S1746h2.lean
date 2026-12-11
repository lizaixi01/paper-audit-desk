import Mathlib
import Audit.A1746

set_option autoImplicit false

namespace Sub.S1746h2

def adj4 (i j : Fin 4) : Bool := i.val / 2 != j.val / 2

theorem solution : ¬ Audit.A1746.claim_2 := by
  intro h
  have hsimple : Audit.A1746.simpleAdj adj4 := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
  have hbip : Audit.A1746.isBipartite adj4 := by
    refine ⟨fun i => decide (i.val < 2), ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [adj4]
  have hadj : ∀ k : Fin 4, adj4 0 k = adj4 1 k := by
    intro k
    fin_cases k <;> decide
  have hdeg : Audit.A1746.vertexDegree adj4 0 = Audit.A1746.vertexDegree adj4 1 := by decide
  have hrow : (fun k => ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746.somborMat adj4) 0 k) = (fun k => ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746.somborMat adj4) 1 k) := by
    funext k
    simp [Audit.A1746.somborMat, Audit.A1746.somborSquare, hadj, hdeg]
  have hdet : ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746.somborMat adj4).det = 0 := by
    first | exact Matrix.det_zero_of_row_eq (by decide) hrow | simp [Matrix.det_fin_four, Audit.A1746.somborMat, Audit.A1746.somborSquare, adj4]
  have hm2 : Audit.A1746.matchingWeight adj4 (Audit.A1746.somborSquare adj4) 2 = 128 := by decide
  have hrange : List.range (4 / 2 + 1) = [0, 1, 2] := by decide
  have hrhs : Audit.A1746.matchingPolynomial adj4 (Audit.A1746.somborSquare adj4) 0 = 128 := by
    simp [Audit.A1746.matchingPolynomial, hrange, hm2] <;> norm_num
  have hspec := h 4 adj4 hsimple hbip 0
  rw [hdet, hrhs] at hspec
  norm_num at hspec

end Sub.S1746h2
