import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s28

noncomputable def integratedLargeDepthTime
    (tau s u0 uf : ℝ) (N_l : ℕ) : ℝ :=
  (tau / (N_l : ℝ)) *
    ((1 / (s ^ 2)) * Real.log ((uf * (u0 - s)) / (u0 * (uf - s)))
      + 1 / (s * u0) - 1 / (s * uf))

def solvesLargeDepthField
    (tau s : ℝ) (N_l : ℕ) (u : ℝ → ℝ) (t u0 uf : ℝ) : Prop :=
  0 ≤ t ∧ u (0 : ℝ) = u0 ∧ u t = uf ∧
    ∀ r ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt u
        (((N_l : ℝ) * (u r) ^ 2 * (s - u r)) / tau)
        (Set.Icc (0 : ℝ) t) r

def claim_1 : Prop :=
  ∀ (tau s u0 uf t : ℝ) (N_l : ℕ) (u : ℝ → ℝ),
    0 < tau →
    0 < s →
    0 < N_l →
    u0 ≠ 0 →
    uf ≠ 0 →
    u0 ≠ s →
    uf ≠ s →
    0 < (uf * (u0 - s)) / (u0 * (uf - s)) →
    solvesLargeDepthField tau s N_l u t u0 uf →
    t = integratedLargeDepthTime tau s u0 uf N_l

end Audit.A10265s28
