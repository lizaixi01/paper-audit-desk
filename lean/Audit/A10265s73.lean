import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s73

noncomputable def gaussianDensity (z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)

noncomputable def gaussianExpectation (f : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, gaussianDensity z * f z

noncomputable def qNext (g q : ℝ) : ℝ :=
  g ^ 2 * gaussianExpectation (fun z : ℝ => (Real.tanh (Real.sqrt q * z)) ^ 2)

noncomputable def iterateQ (g : ℝ) : ℕ → ℝ → ℝ
  | 0, q => q
  | n + 1, q => qNext g (iterateQ g n q)

def StableFixedPoint (g q : ℝ) : Prop :=
  qNext g q = q ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ q0 : ℝ, 0 ≤ q0 → |q0 - q| < δ →
        Filter.Tendsto (fun n : ℕ => iterateQ g n q0) Filter.atTop (nhds q)

def criticalGain : ℝ := 1

noncomputable def claim_1 : Prop :=
  criticalGain = 1 ∧
  (∀ g : ℝ, g < criticalGain →
    ∀ q : ℝ, qNext g q = q ↔ q = 0) ∧
  (∀ g : ℝ, criticalGain < g →
    qNext g 0 = 0 ∧
      ¬ StableFixedPoint g 0 ∧
      ∃ qInf : ℝ, 0 < qInf ∧ StableFixedPoint g qInf)

end Audit.A10265s73
