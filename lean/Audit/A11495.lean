import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11495

open scoped BigOperators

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

def distinctSeq (a : ℕ → ℤ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n

noncomputable def logFactor (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) /
    Real.sqrt (Real.log (Real.log (N : ℝ)))

-- [REPAIR] IMPLICIT_GUARD: Explicitly states the standing condition `0 ≤ s` from Section 1
-- (L80-L82, interval `[-s, s]` with `s ≥ 0`; the variance inequality fails for `s < 0`, while
-- the degenerate case `s = 0` still holds with LHS = 0 a.e. even though the printed proof divides by `s` at L279-L295).
/-- Lemma 3: L2 variance estimate for pair correlations, with implied constant independent
    of `a` and `N`, and also uniform in `s` whenever `s` is bounded away from `0` and `∞`. -/
def claim_1 : Prop :=
  ∃ kappaHat : ℝ,
    (∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℕ → ℤ), distinctSeq a →
      ∀ (N : ℕ),
        0 < Real.log (N : ℝ) →
        0 < Real.log (Real.log (N : ℝ)) →
        0 < Real.log (Real.log (Real.log (N : ℝ))) →
        2 * s ≤ (N : ℝ) →
        (∫ α in (0 : ℝ)..1,
          (pairCorrelation a s N α - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2) ≤
          C * (additiveEnergy (truncation a N) : ℝ) * ((N : ℝ) ^ (-3 : ℤ)) *
            Real.exp (kappaHat * logFactor N)) ∧
    (∀ s₀ s₁ : ℝ, 0 < s₀ → s₀ ≤ s₁ → ∃ C : ℝ, 0 < C ∧
      ∀ s : ℝ, s₀ ≤ s → s ≤ s₁ →
      ∀ (a : ℕ → ℤ), distinctSeq a →
      ∀ (N : ℕ),
        0 < Real.log (N : ℝ) →
        0 < Real.log (Real.log (N : ℝ)) →
        0 < Real.log (Real.log (Real.log (N : ℝ))) →
        2 * s ≤ (N : ℝ) →
        (∫ α in (0 : ℝ)..1,
          (pairCorrelation a s N α - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2) ≤
          C * (additiveEnergy (truncation a N) : ℝ) * ((N : ℝ) ^ (-3 : ℤ)) *
            Real.exp (kappaHat * logFactor N))

end Audit.A11495
