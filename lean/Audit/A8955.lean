import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8955

def claim_1 : Prop :=
  ∀ {N : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (x xS xSp : EuclideanSpace ℝ (Fin N)),
    x = xS + xSp →
    xS ∈ S →
    xSp ∈ S.orthogonal →
    Metric.infDist x (S : Set (EuclideanSpace ℝ (Fin N))) = ‖xSp‖

noncomputable def appAvgTime (γ ε δ N K ϕ : ℝ) : ℝ :=
  (Real.log ε / 2 / Real.log γ + 1) *
    ((4 * ϕ ^ 2 * (Real.log (2 / δ)) / (K * ε)) *
      (Real.log ε / 2 / (N * Real.log γ) + 1 / N +
        (1 - γ ^ 2 * ε ^ 2 / 4) / (1 - γ ^ 2) * (1 - 1 / N)) + 1)

def claim_2 : Prop :=
  ∀ (N K ϕ ε δ γ₁ γ₂ : ℝ),
    0 < N → 0 < K → 0 < ϕ →
    0 < ε → ε < 1 → 0 < δ → δ < 1 →
    0 < γ₁ → γ₁ ≤ γ₂ → γ₂ < 1 →
    appAvgTime γ₁ ε δ N K ϕ ≤ appAvgTime γ₂ ε δ N K ϕ

end Audit.A8955
