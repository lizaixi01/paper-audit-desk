import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9836s1

open Complex Filter Topology MeasureTheory


noncomputable def dg (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-s) * (Gamma s * Gamma ((a : ℂ)⁻¹ - s) / Gamma ((a : ℂ)⁻¹))

noncomputable def arcTerm (a r : ℝ) (s : ℂ) (θ : ℝ) : ℂ :=
  I * (r : ℂ) ^ s * exp (I * s * (θ : ℂ)) /
    (1 - (r : ℂ) * exp ((θ : ℂ) * I)) ^ ((a : ℂ)⁻¹)

noncomputable def arcPart (a r : ℝ) (s : ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, arcTerm a r s θ

noncomputable def edgeTerm (a : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) / (1 + (t : ℂ)) ^ ((a : ℂ)⁻¹)

noncomputable def pathNeg (a : ℝ) (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  (∫ t in p.1..p.2, edgeTerm a s t * exp (-I * Real.pi * s)) +
    arcPart a p.2 s +
    (∫ t in p.2..p.1, edgeTerm a s t * exp (I * Real.pi * s))

def claim_1 : Prop :=
  ∀ (a : ℝ) (s : ℂ), 0 < a → a < 1 → 0 < s.re → s.re < a⁻¹ →
    sin (Real.pi * s) ≠ 0 →
    IntegrableOn (edgeTerm a s) (Set.Ioi (0 : ℝ)) ∧
    (a : ℂ) ^ s * dg a s = (∫ t in Set.Ioi (0 : ℝ), edgeTerm a s t) ∧
    ∃ w : ℂ, Tendsto (pathNeg a s) (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 w) ∧
      (a : ℂ) ^ s * dg a s = w / (2 * I * sin (Real.pi * s))

end Audit.A9836s1
