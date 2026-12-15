import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s22

open Real

/-- The bounds for the entanglement-assisted capacity `C_E` of the quantum
Gaussian channel with amplification/attenuation parameter `k`, noise `N`,
and average signal energy `S`, as printed for the case `k ≥ 1`. -/
def claim_1 : Prop :=
  ∀ (k S N C_E : ℝ),
    1 ≤ k → 0 < S → k^2 < N →
    log (1 + k^2 * S / (N + 1)) ≤ C_E ∧
      C_E ≤ log (1 + (S + 1) / (N / k^2 - 1))

end Audit.A3828s22
