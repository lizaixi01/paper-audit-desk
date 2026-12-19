import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7573

open scoped BigOperators

/- Corrected statement of Lemma 2 for arXiv math/0611932: all time indices
   range over the nonnegative integers Z_+ = N, as in the paper. -/

/-- All times appearing in the delayed asynchronous model: update times and
delayed instants, indexed by k : N. -/
def delayedTimes (n : ℕ) (t : Fin n → ℕ → ℝ) (tau : Fin n → ℕ → Fin n → ℝ)
    (N : Fin n → ℕ → Set (Fin n)) : Set ℝ :=
  {s | (∃ (i : Fin n) (k : ℕ), t i k = s) ∨
       (∃ (i : Fin n) (k : ℕ) (j : Fin n), j ∈ N i k ∧ t i k - tau i k j = s)}

/-- Lemma 2: in the delayed asynchronous system the merged time sequence has at
most m n (K (n - 1) + 1) elements in each update interval, where
m = (floor (tauu / taul) + 1) (n - 1) + 1. -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (K : ℕ) (taul tauu : ℝ) (t : Fin n → ℕ → ℝ)
    (tau : Fin n → ℕ → Fin n → ℝ) (N : Fin n → ℕ → Set (Fin n)),
    0 < taul →
    (∀ (i : Fin n) (k : ℕ), taul ≤ t i (k + 1) - t i k) →
    (∀ (i : Fin n) (k : ℕ), t i (k + 1) - t i k ≤ tauu) →
    (∀ (i : Fin n) (k : ℕ) (j : Fin n), j ∈ N i k → 0 ≤ tau i k j) →
    (∀ (i : Fin n) (k : ℕ) (j : Fin n), j ∈ N i k → tau i k j ≤ (K : ℝ) * taul) →
    (∀ (i : Fin n) (k : ℕ), (N i k).ncard ≤ n - 1) →
    ∀ (i : Fin n) (k : ℕ),
      (delayedTimes n t tau N ∩ Set.Ico (t i k) (t i (k + 1))).ncard
        ≤ ((Nat.floor (tauu / taul) + 1) * (n - 1) + 1) * n * (K * (n - 1) + 1)

end Audit.A7573
