import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2347

open Finset
open scoped BigOperators

def signedFirst : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => signedFirst n m - (n : ℤ) * signedFirst n (m + 1)

def second : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => second n m + (m + 1) * second n (m + 1)

noncomputable def daehee (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) *
    ∑ j ∈ range (n + 1), lam ^ j * (signedFirst (n + 1) (j + 1) : ℝ) /
      (((j : ℝ) + 1) ^ (k - 1))

noncomputable def printedFirst (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) *
    ∑ j ∈ range n, ((j : ℝ) + 1) * daehee lam k j * second (n + 1) (j + 1)

noncomputable def printedSecond (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) *
    ∑ j ∈ range n, ((j : ℝ) + 1) * daehee lam k j * second (n + 1) (j + 1)

def claim_1 : Prop :=
  ∀ (lam : ℝ) (k : ℤ) (n : ℕ),
    lam ^ n / (((n : ℝ) + 1) ^ k) = printedFirst lam k n ∧
    printedFirst lam k n = printedSecond lam k n

theorem refute_claim_1 : ¬ claim_1 := by
  intro printed
  have value := (printed 1 1 0).1
  simp [printedFirst] at value

end Audit.A2347
