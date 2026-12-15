import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s4

open MeasureTheory

noncomputable def baseRate (k : ℕ) (μt : Measure ((Fin k → ℝ) × ℝ)) : ℝ :=
  (μt {z : (Fin k → ℝ) × ℝ | z.2 = 1}).toReal

noncomputable def cfp (k : ℕ) (μt : Measure ((Fin k → ℝ) × ℝ))
    (h : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ z in {z : (Fin k → ℝ) × ℝ | z.2 = 0}, h z.1 ∂μt) /
    (μt {z : (Fin k → ℝ) × ℝ | z.2 = 0}).toReal

noncomputable def cfn (k : ℕ) (μt : Measure ((Fin k → ℝ) × ℝ))
    (h : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ z in {z : (Fin k → ℝ) × ℝ | z.2 = 1}, (1 - h z.1) ∂μt) /
    (μt {z : (Fin k → ℝ) × ℝ | z.2 = 1}).toReal

noncomputable def PerfectlyCalibrated (k : ℕ) (μt : Measure ((Fin k → ℝ) × ℝ))
    (h : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0 : ℝ) 1,
    (∫ z in {z : (Fin k → ℝ) × ℝ | h z.1 = p}, z.2 ∂μt)
      = p * (μt {z : (Fin k → ℝ) × ℝ | h z.1 = p}).toReal

def claim_1 : Prop :=
  ∀ (k : ℕ) (μt : Measure ((Fin k → ℝ) × ℝ)) [IsProbabilityMeasure μt],
    (∀ᵐ z ∂μt, z.2 = 0 ∨ z.2 = 1) →
    ∀ (hstar ht : (Fin k → ℝ) → ℝ),
      (∀ x, hstar x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x, ht x ∈ Set.Icc (0 : ℝ) 1) →
      PerfectlyCalibrated k μt hstar →
      cfn k μt hstar = (1 - baseRate k μt) / baseRate k μt * cfp k μt ht

end Audit.A3066s4
