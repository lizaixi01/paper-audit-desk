import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11486

def overlapCount (A : Finset ℤ) (k : ℤ) : ℕ :=
  (A ∩ A.image (fun a => a + k)).card

def goodSample (N K : ℕ) (A : Finset ℤ) : Prop :=
  (∀ k : ℤ, k ≠ 0 → (overlapCount A k : ℝ) ≤ 2 * (N : ℝ) / (K : ℝ)) ∧
  (∀ k : ℤ, k ≠ 0 → (|k| : ℝ) < (K : ℝ) * (N : ℝ) / 10 →
    (N : ℝ) / (2 * (K : ℝ)) < (overlapCount A k : ℝ)) ∧
  (N : ℝ) / 2 ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ 2 * (N : ℝ)

noncomputable def sampleProbability (N K : ℕ) : ℝ := by
  classical
  let block := Finset.Ioc ((K : ℤ) * (N : ℤ)) (2 * (K : ℤ) * (N : ℤ))
  let p := 1 / (K : ℝ)
  exact ∑ A ∈ block.powerset.filter (goodSample N K),
    p ^ A.card * (1 - p) ^ (block.card - A.card)

-- [REPAIR] QUANTIFIER_SPECIFICATION: The paper states Lemma 6 for a very slowly growing
-- integer-valued function K_N of N without fixing an explicit asymptotic formula. We state
-- the strictly stronger quantitative slow-growth version: there exists a universal constant
-- c > 0 such that for every integer N >= 2 and every integer K >= 1 with K * log N <= c * N,
-- the probability of goodSample N K is strictly positive. This entails the paper's claim for
-- every slowly growing sequence K_N (including K_N = o(N^eps) and sum 1/K_{N_j}^4 = infinity).
/-- Lemma 6 (Appendix): Positive probability of the three autocorrelation and size properties. -/
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (N K : ℕ), 2 ≤ N → 1 ≤ K →
      (K : ℝ) * Real.log (N : ℝ) ≤ c * (N : ℝ) →
      0 < sampleProbability N K

end Audit.A11486
