import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s28

open scoped BigOperators

noncomputable def weightedExpect {N : ℕ} (p : Fin N → ℝ) (φ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, p k * φ k

noncomputable def weightedAverage {N d : ℕ} (p : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, p k • x k

noncomputable def globalObjective {N d : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k : Fin N, p k * F k w

noncomputable def isLLipschitzSmooth {d : ℕ} (L : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖

noncomputable def hasLowerHessianBound {d : ℕ} (Lm : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    -(Lm * (‖x - y‖) ^ 2) ≤
      inner ℝ (gradient F x - gradient F y) (x - y)

noncomputable def isGammaInexact {d : ℕ} (μ γ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w0 wk : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖gradient F wk + μ • (wk - w0)‖ ≤ γ * ‖gradient F w0‖

def claim_1 : Prop :=
  ∀ (N d : ℕ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : Fin N → ℝ) (μ L Lm γ B : ℝ)
    (wt : EuclideanSpace ℝ (Fin d))
    (wk : Fin N → EuclideanSpace ℝ (Fin d)),
    (0 < N) →
    (∀ k : Fin N, 0 ≤ p k) →
    ((∑ k : Fin N, p k) = 1) →
    (∀ k : Fin N, isLLipschitzSmooth L (F k)) →
    (∀ k : Fin N, hasLowerHessianBound Lm (F k)) →
    (0 < Lm) →
    (0 < μ - Lm) →
    (0 ≤ γ ∧ γ ≤ 1) →
    (∀ k : Fin N, isGammaInexact μ γ (F k) wt (wk k)) →
    (gradient (globalObjective p F) wt ≠ 0) →
    (0 ≤ B) →
    (weightedExpect p (fun k : Fin N => (‖gradient (F k) wt‖) ^ 2) ≤
      B ^ 2 * (‖gradient (globalObjective p F) wt‖) ^ 2) →
    ‖weightedAverage p wk - wt‖ ≤
        weightedExpect p (fun k : Fin N => ‖wk k - wt‖) ∧
    weightedExpect p (fun k : Fin N => ‖wk k - wt‖) ≤
        ((1 + γ) / (μ - Lm)) *
          weightedExpect p (fun k : Fin N => ‖gradient (F k) wt‖) ∧
    ((1 + γ) / (μ - Lm)) *
        weightedExpect p (fun k : Fin N => ‖gradient (F k) wt‖) ≤
      ((1 + γ) / (μ - Lm)) *
        Real.sqrt (weightedExpect p
          (fun k : Fin N => (‖gradient (F k) wt‖) ^ 2)) ∧
    ((1 + γ) / (μ - Lm)) *
        Real.sqrt (weightedExpect p
          (fun k : Fin N => (‖gradient (F k) wt‖) ^ 2)) ≤
      (B * (1 + γ) / (μ - Lm)) *
        ‖gradient (globalObjective p F) wt‖

end Audit.A3728s28
