import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8969

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable def truncation (a : ℕ → ℤ) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.range N).image fun i => a (i + 1)

noncomputable def additiveEnergy (A : Finset ℤ) : ℕ := by
  classical
  exact (((A.product A).product (A.product A)).filter
    fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2).card

noncomputable def nearestDist (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

noncomputable def pairCorrelation (a : ℕ → ℤ) (s : ℝ) (N : ℕ) (α : ℝ) : ℝ := by
  classical
  exact (((Finset.range N).offDiag.filter fun ij =>
    nearestDist (α * ((a (ij.1 + 1) : ℝ) - (a (ij.2 + 1) : ℝ))) ≤ s / (N : ℝ)).card : ℝ) /
      (N : ℝ)

def distinctPositive (a : ℕ → ℤ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n

noncomputable def logFactor (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) /
    Real.sqrt (Real.log (Real.log (N : ℝ)))

def claim_1 : Prop :=
  ∃ kappaHat : ℝ, 0 < kappaHat ∧ ∃ N₀ : ℕ, ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, N₀ ≤ N →
      ∀ (a : ℕ → ℤ), distinctPositive a → 2 * s ≤ (N : ℝ) →
        ∫ α in (0 : ℝ)..1,
          (pairCorrelation a s N α - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2 ≤
          C * (additiveEnergy (truncation a N) : ℝ) * (N : ℝ) ^ (-3 : ℤ) *
            Real.exp (kappaHat * logFactor N)

end Audit.A8969
