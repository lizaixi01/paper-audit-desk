import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9833s2

open Complex Filter Topology MeasureTheory


noncomputable def dg (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-s) * (Gamma s * Gamma ((a : ℂ)⁻¹ - s) / Gamma ((a : ℂ)⁻¹))

def claim_1 : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 → ∀ k : ℕ, 0 < k →
    let d := ∏ j ∈ Finset.range k, (1 - ((j : ℂ) + 2) * a)
    d ≠ 0 ∧
    dg a ((k : ℂ) + 1) = ((k : ℂ) / (1 - (a : ℂ) * (k + 1))) * dg a k ∧
    (2 ≤ k → dg a ((k : ℂ) + 1) =
      ((k : ℂ) * (k - 1)) / ((1 - (a : ℂ) * (k + 1)) * (1 - (a : ℂ) * k)) * dg a (k - 1)) ∧
    dg a ((k : ℂ) + 1) = ((k.factorial : ℂ) / d) * dg a 1

end Audit.A9833s2
