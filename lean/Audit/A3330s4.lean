import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s4

noncomputable def binomialMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

noncomputable def binomialProbability (n : ℕ) (p : ℝ) (event : ℕ → Prop) : ℝ :=
  letI := Classical.propDecidable
  ∑ k ∈ Finset.range (n + 1), if event k then binomialMass n p k else 0

noncomputable def binomialMean (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * p

def claim_1 : Prop :=
  ∀ (n : ℕ) (p ε : ℝ),
    0 ≤ p → p ≤ 1 → 0 < ε →
    binomialProbability n p
      (fun k => |(k : ℝ) - binomialMean n p| ≥ ε * binomialMean n p) ≤
      2 * Real.exp (-(ε ^ 2 * binomialMean n p) / 2)

end Audit.A3330s4
