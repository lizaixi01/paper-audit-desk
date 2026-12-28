import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s26

noncomputable def proximalObjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (μ : ℝ) (w0 : E) : E → ℝ :=
  fun w => F w + μ / 2 * ‖w - w0‖ ^ 2

noncomputable def IsExactMinimizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (m : E) : Prop :=
  ∀ x : E, f m ≤ f x

noncomputable def IsGammaInexact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (μ γ : ℝ) (w0 wk : E) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧
    ‖fderiv ℝ (proximalObjective F μ w0) wk‖ ≤
      γ * ‖fderiv ℝ (proximalObjective F μ w0) w0‖

noncomputable def HessianLowerBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lminus : ℝ) (F : E → ℝ) : Prop :=
  Differentiable ℝ F ∧
    ∀ x y : E,
      -Lminus * ‖x - y‖ ^ 2 ≤
        ((fderiv ℝ F x) (x - y)) - ((fderiv ℝ F y) (x - y))

noncomputable def claim_1 : Prop :=
  ∀ {d N : ℕ} (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin N) (μ Lminus γ : ℝ)
    (w0 wk what : EuclideanSpace ℝ (Fin d)),
    0 < Lminus →
    0 < μ - Lminus →
    HessianLowerBound Lminus (F k) →
    IsExactMinimizer (proximalObjective (F k) μ w0) what →
    IsGammaInexact (F k) μ γ w0 wk →
    ‖what - wk‖ ≤ (γ / (μ - Lminus)) * ‖fderiv ℝ (F k) w0‖

end Audit.A3728s26
