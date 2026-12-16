import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s5

/-- Exponential rate in the proof of Lemma 2.2, using the exact printed decimals. -/
def claim_1 : Prop :=
  let c : ℝ := 7.29
  let d : ℝ := 5.14
  let α := (c - 3) / 4
  c * Real.log c - 2 * α * Real.log α - (c - 2 * α) * Real.log (c - 2 * α)
    - d * α ^ 2 < -0.008

end Audit.A4784s5
