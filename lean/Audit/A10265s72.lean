import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s72

noncomputable def gaussianVarMap (phi : ℝ → ℝ) (g q : ℝ) : ℝ :=
  g ^ 2 * ∫ z : ℝ,
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) * (phi (Real.sqrt q * z)) ^ 2

def claim_1 : Prop :=
  (∀ (phi : ℝ → ℝ) (g q : ℝ),
    gaussianVarMap phi g q = g ^ 2 * gaussianVarMap phi 1 q) ∧
  (∀ g : ℝ, ∃ qInf : ℝ,
    0 ≤ qInf ∧
    qInf = gaussianVarMap Real.tanh g qInf ∧
    ∀ eps > 0, ∃ delta > 0, ∀ q0 : ℝ, 0 ≤ q0 → |q0 - qInf| < delta →
      (∀ l : ℕ, |(gaussianVarMap Real.tanh g)^[l] q0 - qInf| < eps) ∧
      Filter.Tendsto (fun l : ℕ => (gaussianVarMap Real.tanh g)^[l] q0) Filter.atTop (nhds qInf))

end Audit.A10265s72
