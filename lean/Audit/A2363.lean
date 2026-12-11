import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2363

open Finset
open scoped BigOperators

noncomputable def halfStar (m : ℕ) (v : Option (Fin m) → ℝ) :
    Option (Fin m) → ℝ
  | none => (m : ℝ) / 2 * v none + (∑ j : Fin m, v (some j)) / 2
  | some j => v (some j) / 2 + v none / 2

def realStarEigenvalues (m : ℕ) : Set ℝ :=
  {x | ∃ v : Option (Fin m) → ℝ, v ≠ 0 ∧ ∀ i, halfStar m v i = x * v i}

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    IsGreatest (realStarEigenvalues (3 * k ^ 2 + 1)) ((3 * (k : ℝ) ^ 2 + 1) / 2)

def counterVector : Option (Fin 13) → ℝ
  | none => 13
  | some _ => 1

theorem sevenEigenvalue : (7 : ℝ) ∈ realStarEigenvalues 13 := by
  refine ⟨counterVector, ?_, ?_⟩
  · intro h
    have hn := congrFun h none
    norm_num [counterVector] at hn
  · intro i
    cases i <;> norm_num [halfStar, counterVector]

theorem refute_claim_1 : ¬ claim_1 := by
  intro printed
  have atTwo := printed 2 (by decide)
  have tooLarge := atTwo.2 (show (7 : ℝ) ∈ realStarEigenvalues (3 * 2 ^ 2 + 1) from sevenEigenvalue)
  norm_num at tooLarge

end Audit.A2363
