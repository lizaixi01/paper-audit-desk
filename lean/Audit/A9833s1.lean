import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9833s1

open Complex Filter Topology MeasureTheory


noncomputable def dg (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-s) * (Gamma s * Gamma ((a : ℂ)⁻¹ - s) / Gamma ((a : ℂ)⁻¹))

noncomputable def adjusted (a : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  (m : ℂ) ^ (-(a : ℂ)⁻¹) *
    ∏ j ∈ Finset.range m,
      (1 + z / ((j : ℂ) + 1)) * (1 + ((a : ℂ)⁻¹ - z) / ((j : ℂ) + 1))

def claim_1 : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 → ∀ z : ℂ,
    ∃ w : ℂ, Tendsto (adjusted a z) atTop (𝓝 w) ∧
      (dg a z)⁻¹ = (a : ℂ) ^ z * z * ((a : ℂ)⁻¹ - z) * Gamma ((a : ℂ)⁻¹) * w

end Audit.A9833s1
