import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s51

noncomputable def sqrtTerm (c0 s : ℝ) : ℝ :=
  Real.sqrt (c0 ^ 2 + s ^ 2)

noncomputable def antiderivativeExpression (c0 s θ : ℝ) : ℝ :=
  Real.log ((sqrtTerm c0 s + c0 + s * Real.tanh (θ / 2)) /
    (sqrtTerm c0 s - c0 - s * Real.tanh (θ / 2)))

noncomputable def finalCoordinate (c0 s ε : ℝ) : ℝ :=
  Real.arsinh ((1 - ε) * s / c0)

noncomputable def learningTime (τ s c0 θ0 ε : ℝ) : ℝ :=
  (τ / sqrtTerm c0 s) *
    (antiderivativeExpression c0 s (finalCoordinate c0 s ε) -
      antiderivativeExpression c0 s θ0)

noncomputable def claim_1 : Prop :=
  ∃ δc δθ C ε0 : ℝ,
    0 < δc ∧ 0 < δθ ∧ 0 < C ∧ 0 < ε0 ∧ ε0 < 1 ∧
    ∀ τ s c0 θ0 : ℝ,
      0 < τ → 0 < s → 0 < c0 → c0 < δc → |θ0| < δθ →
        θ0 < Real.arsinh (s / c0) →
          ∀ ε : ℝ,
            0 < ε → ε < ε0 →
              |learningTime τ s c0 θ0 ε| ≤
                C * (τ / s) * (1 + Real.log (1 / ε))

end Audit.A10265s51
