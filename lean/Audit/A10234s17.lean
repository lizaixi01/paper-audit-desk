import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s17

noncomputable def C (d : ℕ) (α : ℝ) : ℝ :=
  (2 * Real.rpow Real.pi ((d : ℝ) / 2) * Real.Gamma (1 - α / 2)) /
    (α * Real.rpow 2 α * Real.Gamma (((d : ℝ) + α) / 2))

noncomputable def c (d : ℕ) : ℝ := C d 1

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d →
    c d = C d 1 ∧
      C d 1 = Real.rpow Real.pi ((1 + (d : ℝ)) / 2) /
        Real.Gamma ((1 + (d : ℝ)) / 2)

end Audit.A10234s17
