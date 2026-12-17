import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6049s1

open scoped Classical

/-- A subset B of Fin n contains a non-trivial k-term arithmetic progression. -/
def HasKTermAP {n : ℕ} (k : ℕ) (B : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → ∃ x : Fin n, x.val = a + j * d ∧ x ∈ B

/-- Number of m-element subsets of Fin n containing no non-trivial k-term AP. -/
noncomputable def apFreeCount (n k m : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun B => ¬ HasKTermAP k B)).card

/-- Theorem 1.1 of arXiv:1204.6530v2:
For every β > 0 and k ≥ 2, there exist C > 0 and n₀ ∈ ℕ such that for every n ≥ n₀
and every m ≥ C * n^(1 - 1/(k - 1)), the number of m-subsets of {1, ..., n} containing
no k-term AP is at most Nat.choose ⌊β * n⌋₊ m. -/
def claim_1 : Prop :=
  ∀ β : ℝ, 0 < β →
    ∀ k : ℕ, 2 ≤ k →
      ∃ C : ℝ, 0 < C ∧
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ m : ℕ, C * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) ≤ (m : ℝ) →
            apFreeCount n k m ≤ Nat.choose ⌊β * (n : ℝ)⌋₊ m

end Audit.A6049s1
