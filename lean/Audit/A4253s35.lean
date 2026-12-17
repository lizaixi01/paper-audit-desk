import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s35

open scoped Classical

/-- A `k`-subset `R` of `Fin n` is a non-trivial `k`-term arithmetic progression. -/
def IsKTermAP {n : ℕ} (k : ℕ) (R : Finset (Fin n)) : Prop :=
  R.card = k ∧ ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j : ℕ, j < k ∧ t.val = a + j * d

/-- The finset of all non-trivial `k`-term arithmetic progressions contained in `A ⊆ Fin n`. -/
noncomputable def kTermAPs {n : ℕ} (k : ℕ) (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (A.powersetCard k).filter (IsKTermAP k)

/-- Lemma 4.2 of arXiv:1204.6530v2 (Varnavides' theorem):
For every positive `δ` and `k ≥ 2`, there exists a positive `ε` such that for all
sufficiently large `n`, every subset of `[n]` with at least `δ * n` elements contains
at least `ε * n^2` non-trivial `k`-term arithmetic progressions. -/
def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ δ : ℝ, 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ A : Finset (Fin n),
            δ * (n : ℝ) ≤ (A.card : ℝ) →
            ε * (n : ℝ) ^ 2 ≤ ((kTermAPs k A).card : ℝ)

end Audit.A4253s35
