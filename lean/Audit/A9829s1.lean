import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9829s1

open Complex MeasureTheory


noncomputable def arcTerm (a r : ℝ) (s : ℂ) (θ : ℝ) : ℂ :=
  I * (r : ℂ) ^ s * exp (I * s * (θ : ℂ)) /
    (1 - (r : ℂ) * exp ((θ : ℂ) * I)) ^ ((a : ℂ)⁻¹)

noncomputable def arcPart (a r : ℝ) (s : ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, arcTerm a r s θ

def claim_1 : Prop :=
  ∀ (a R δ : ℝ) (s : ℂ), 0 < a → a < 1 → 0 < s.re → s.re < a⁻¹ →
    0 < δ → δ < 1 → δ < R → R ≠ 1 →
    IntervalIntegrable (arcTerm a δ s) volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (arcTerm a R s) volume (-Real.pi) Real.pi ∧
    arcPart a δ s = arcPart a R s

end Audit.A9829s1
