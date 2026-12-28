import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s5

noncomputable def chiSquareLaw (d : ℕ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map
    (fun x : Fin d → ℝ => ∑ i : Fin d, (x i) ^ 2)
    (MeasureTheory.Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal (0 : ℝ) 1))

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (t : ℝ), 0 < t →
    ((chiSquareLaw d) {y : ℝ | y - (d : ℝ) ≥ t * Real.sqrt (2 * (d : ℝ)) + t ^ 2}).toReal ≤
        Real.exp (-(t ^ 2 / 2)) ∧
      ((chiSquareLaw d) {y : ℝ | y - (d : ℝ) ≤ -(t * Real.sqrt (2 * (d : ℝ)))}).toReal ≤
        Real.exp (-(t ^ 2 / 2))

end Audit.A10219s5
