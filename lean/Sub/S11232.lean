import Audit.A9077
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11232

open Audit.A9077 Matrix

def left9077 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![0,1,1,1,0; 1,0,1,1,0; 1,1,0,0,0; 1,1,0,0,0; 0,0,0,0,0]

def right9077 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![0,1,1,1,1; 1,0,1,0,0; 1,1,0,0,0; 1,1,1,0,0; 1,0,0,0,0]

def basic9077 (A : Matrix (Fin 5) (Fin 5) ℕ) : Bool :=
  (List.finRange 5).all fun i =>
    (List.finRange 5).all fun j =>
      decide ((A i j = 0 ∨ A i j = 1) ∧ (i = j → A i j = 0) ∧
        (i.val = 0 → j.val = 1 → A i j = 1 ∧ A j i = 1) ∧
        (i.val + 2 = 5 → j.val + 1 = 5 → A i j = 0 ∧ A j i = 0)) &&
      (List.finRange 5).all fun h =>
        (List.finRange 5).all fun k =>
          decide (A i j = 1 → h.val ≤ i.val → k.val ≤ j.val → h ≠ k → A h k = 1)

theorem interpret9077 (A : Matrix (Fin 5) (Fin 5) ℕ) (hv : basic9077 A = true) : inSStar A := by
  simp only [basic9077, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  refine ⟨by decide, fun i j => (hv i j).1.1, fun i => (hv i i).1.2.1 rfl,
    fun i j => (hv i j).1.2.2.1, fun i j => (hv i j).1.2.2.2, fun i j => (hv i j).2⟩

theorem left_ok9077 : inSSymStar left9077 := by
  refine ⟨interpret9077 _ (by decide +kernel), Matrix.IsSymm.ext ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem right_ok9077 : inSStar right9077 := interpret9077 _ (by decide +kernel)

theorem params9077 :
    paramC right9077 = paramC left9077 ∧
    paramV left9077 < paramV right9077 ∧
    paramS left9077 ≤ paramS right9077 := by
  decide +kernel

theorem charLeft9077 :
    (left9077.map (Nat.cast : ℕ → ℂ)).charpoly =
    Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 := by
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_succ, Matrix.charmatrix_apply, Matrix.diagonal_apply, left9077]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ,
    Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.charmatrix_apply]
  norm_num [Matrix.diagonal_apply, Fin.succAbove]
  ring

theorem charRight9077 :
    (right9077.map (Nat.cast : ℕ → ℂ)).charpoly =
    Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 := by
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_succ, Matrix.charmatrix_apply, Matrix.diagonal_apply, right9077]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ,
    Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.charmatrix_apply]
  norm_num [Matrix.diagonal_apply, Fin.succAbove]
  ring

theorem solution : ¬ Audit.A9077.claim_2 := by
  intro hp
  obtain ⟨hc, hv, hs⟩ := params9077
  have h := hp 5 left9077 right9077 left_ok9077 right_ok9077 hc hv hs
  have heq : matRadius left9077 = matRadius right9077 := by
    unfold matRadius
    rw [charLeft9077, charRight9077]
  exact (ne_of_lt h) heq

end Sub.S11232
