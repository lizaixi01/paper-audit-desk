import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8990

open MeasureTheory
open scoped ENNReal

noncomputable def randomSet (K N : ℕ) (ω : Fin (K * N) → Bool) : Finset ℤ := by
  classical
  exact (Finset.univ.filter fun i => ω i = true).image fun i => (K * N : ℤ) + ((i : ℕ) + 1)

noncomputable def bernoulliMeasure (K : ℕ) : Measure Bool :=
  (K : ℝ≥0∞)⁻¹ • Measure.dirac true + (1 - (K : ℝ≥0∞)⁻¹) • Measure.dirac false

def verySlowlyGrowing (K : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → (K N : ℝ) ≤ (N : ℝ) ^ ε

def claim_1 : Prop :=
  ∀ K : ℕ → ℕ, (∀ N, 0 < K N) → verySlowlyGrowing K →
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      0 < Measure.pi (fun _ : Fin (K N * N) => bernoulliMeasure (K N))
        {ω | (∀ k : ℤ, k ≠ 0 →
              (((randomSet (K N) N ω) ∩ ((randomSet (K N) N ω).image fun x => x + k)).card : ℝ) ≤
                2 * (N : ℝ) / (K N : ℝ)) ∧
            (∀ k : ℤ, k ≠ 0 → |(k : ℝ)| < (K N : ℝ) * (N : ℝ) / 10 →
              (N : ℝ) / (2 * (K N : ℝ)) <
                (((randomSet (K N) N ω) ∩ ((randomSet (K N) N ω).image fun x => x + k)).card : ℝ)) ∧
            ((N : ℝ) / 2 ≤ ((randomSet (K N) N ω).card : ℝ) ∧
              ((randomSet (K N) N ω).card : ℝ) ≤ 2 * (N : ℝ))}

end Audit.A8990
