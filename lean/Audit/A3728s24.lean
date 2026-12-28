import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s24

noncomputable def localResidual {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (w₀ w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient F w + μ • (w - w₀)

noncomputable def IsGammaInexact {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (μ γ : ℝ)
    (w₀ w : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧
    ‖localResidual F μ w₀ w‖ ≤
      γ * ‖localResidual F μ w₀ w₀‖

noncomputable def claim_1 : Prop :=
  ∀ (d N : ℕ) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ γ : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (wLocal : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin N),
    IsGammaInexact (F k) μ γ (w t) (wLocal (t + 1) k) →
      ∃ e : EuclideanSpace ℝ (Fin d),
        localResidual (F k) μ (w t) (wLocal (t + 1) k) - e = 0 ∧
        ‖e‖ ≤ γ * ‖gradient (F k) (w t)‖

end Audit.A3728s24
