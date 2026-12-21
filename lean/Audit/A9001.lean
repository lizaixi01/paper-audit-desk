import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9001

def inProbabilityToZero {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Z : ℕ → Ω → ENNReal) : Prop :=
  ∀ ε : ENNReal, 0 < ε →
    Filter.Tendsto (fun n => P {ω | ε ≤ Z n ω}) Filter.atTop (nhds 0)

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (Xnext : ℕ → Ω → ℝ)
    (Cn Cstar : ℕ → Ω → ℝ → Set ℝ)
    (paperAssumptions : Prop),
    paperAssumptions →
      inProbabilityToZero P (fun n ω =>
        MeasureTheory.MeasureSpace.volume (symmDiff (Cn n ω (Xnext n ω)) (Cstar n ω (Xnext n ω))))

end Audit.A9001
