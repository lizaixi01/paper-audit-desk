import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s30

noncomputable def lambdaOneOpt (N : ℕ) (s τ : ℝ) : ℝ :=
  ((N : ℝ) - 1) * (1 / τ) *
    Real.rpow s ((2 * (N : ℝ) - 4) / ((N : ℝ) - 1))

noncomputable def alphaOpt (c τ s : ℝ) (N : ℕ) : ℝ :=
  c / lambdaOneOpt N s τ

def IsOAtTopLargeDepth (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
    ∀ N : ℕ, N0 ≤ N → |f N| ≤ C * |g N|

noncomputable def tThree (c s u0 uf : ℝ) : ℝ :=
  c * Real.log ((uf * (s - u0)) / (u0 * (s - uf)))

noncomputable def tInfty (c s u0 uf : ℝ) : ℝ :=
  c * (Real.log ((uf * (u0 - s)) / (u0 * (uf - s))) +
    s / u0 - s / uf)

noncomputable def delayAtCutoff (c s ε : ℝ) : ℝ :=
  tInfty c s ε (s - ε) - tThree c s ε (s - ε)

def IsOSmallPositiveUnderHalf (s : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ 2 * ε0 < s ∧
    ∀ ε : ℝ, 0 < ε → ε < ε0 → |f ε| ≤ C * |g ε|

noncomputable def claim_1 : Prop :=
  (∀ (c τ s : ℝ), 0 < c → 0 < τ → 0 < s →
    IsOAtTopLargeDepth
      (fun N : ℕ => alphaOpt c τ s N)
      (fun N : ℕ => 1 / ((N : ℝ) * s ^ 2))) ∧
  (∀ (c s : ℝ), 0 < c → 0 < s →
    IsOSmallPositiveUnderHalf s
      (fun ε : ℝ => delayAtCutoff c s ε)
      (fun ε : ℝ => c * s / ε))

end Audit.A10265s30
