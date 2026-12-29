import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s47

noncomputable def paperTimeScale (learningRate : ℝ) : ℝ := 1 / learningRate

noncomputable def paperScalarModeDynamics
    (tau modeStrength : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    tau * deriv a t = b t * (modeStrength - a t * b t) ∧
    tau * deriv b t = a t * (modeStrength - a t * b t)

noncomputable def paperHyperbolicCoordinate
    (c0 : ℝ) (a b theta : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (a t = Real.sqrt c0 * Real.cosh (theta t / 2) ∧
      b t = Real.sqrt c0 * Real.sinh (theta t / 2)) ∨
    (a t = Real.sqrt c0 * Real.sinh (theta t / 2) ∧
      b t = Real.sqrt c0 * Real.cosh (theta t / 2))

def claim_1 : Prop :=
  ∀ (learningRate modeStrength c0 : ℝ) (a b theta : ℝ → ℝ),
    0 < learningRate →
    0 ≤ modeStrength →
    0 < c0 →
    Differentiable ℝ a →
    Differentiable ℝ b →
    Differentiable ℝ theta →
    paperScalarModeDynamics (paperTimeScale learningRate) modeStrength a b →
    paperHyperbolicCoordinate c0 a b theta →
    ∀ t : ℝ, 0 ≤ t →
      paperTimeScale learningRate * deriv theta t =
        modeStrength - c0 * Real.sinh (theta t)

end Audit.A10265s47
