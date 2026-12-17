import Audit.A1746
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6191

open Audit.A1746

def c4Adj : Fin 4 → Fin 4 → Bool :=
  fun i j => decide ((i.val + j.val) % 2 = 1)

lemma c4_simple : simpleAdj c4Adj := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

lemma c4_bipartite : isBipartite c4Adj := by
  refine ⟨fun i => decide (i.val % 2 = 0), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma c4_det_zero : ((0 : ℝ) • 1 - adjacencyMat c4Adj).det = 0 := by
  apply Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := (2 : Fin 4)) (by decide)
  ext k
  fin_cases k <;> simp [adjacencyMat, c4Adj]

lemma c4_matchingPoly_zero : matchingPolynomial c4Adj (fun _ => 1) 0 = 2 := by
  have hw0 : matchingWeight c4Adj (fun _ => 1) 0 = 1 := by decide
  have hw1 : matchingWeight c4Adj (fun _ => 1) 1 = 4 := by decide
  have hw2 : matchingWeight c4Adj (fun _ => 1) 2 = 2 := by decide
  have hrange : List.range (4 / 2 + 1) = [0, 1, 2] := by decide
  unfold matchingPolynomial
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw0, hw1, hw2]
  norm_num

theorem solution : ¬ Audit.A1746.claim_1 := by
  intro h
  have heq := h 4 c4Adj c4_simple c4_bipartite 0
  rw [c4_det_zero, c4_matchingPoly_zero] at heq
  norm_num at heq

end Sub.S6191
