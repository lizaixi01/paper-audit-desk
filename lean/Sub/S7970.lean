import Mathlib
import Audit.A2407

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7970

open Audit.A2407

open Finset

-- A letter contains the complex argument and the positive weight of a
-- generalized harmonic sum. Summations use the inclusive upper bound.
noncomputable def harmonicWord : List (ℂ × ℕ) → ℕ → ℂ
  | [], _ => 1
  | (x,a)::L, n => ∑ k ∈ range n, term x a k * harmonicWord L (k+1)

theorem wordSucc (x : ℂ) (a : ℕ) (L : List (ℂ × ℕ)) (n : ℕ) :
    harmonicWord ((x,a)::L) (n+1) =
      harmonicWord ((x,a)::L) n + term x a n * harmonicWord L (n+1) := by
  simp only [harmonicWord, sum_range_succ]

theorem wordDiag (x y : ℂ) (a b n : ℕ) :
    term (x*y) (a+b) n = term x a n * term y b n := by
  unfold term
  rw [mul_pow,pow_add _ a b,div_mul_div_comm]

-- Equation (24) for two nonempty words of arbitrary lengths. At a new
-- index the diagonal contributes to both sums and must be subtracted once.
theorem fullStuffle (x y : ℂ) (a b : ℕ) (L R : List (ℂ × ℕ)) (n : ℕ) :
    harmonicWord ((x,a)::L) n * harmonicWord ((y,b)::R) n =
      (∑ k ∈ range n, term x a k * harmonicWord L (k+1) * harmonicWord ((y,b)::R) (k+1)) +
      (∑ k ∈ range n, term y b k * harmonicWord ((x,a)::L) (k+1) * harmonicWord R (k+1)) -
      ∑ k ∈ range n, term (x*y) (a+b) k * harmonicWord L (k+1) * harmonicWord R (k+1) := by
  induction n with
  | zero => simp [harmonicWord]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ _ n, sum_range_succ _ n, wordSucc, wordSucc,
      wordDiag x y a b n]
    linear_combination ih

theorem singleWord (x : ℂ) (a n : ℕ) : harmonicWord [(x,a)] n = H x a n := by
  simp [harmonicWord,H]

theorem prove_claim_2 : Audit.A2407.claim_2 := by
  intro x y a b n _ _ _
  have h := fullStuffle x y a b [] [] n
  simp only [singleWord,show ∀ j, harmonicWord [] j = 1 from fun _ => rfl,mul_one] at h
  exact h

end Sub.S7970
