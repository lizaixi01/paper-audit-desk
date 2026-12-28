import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s55

noncomputable def paperStandardGaussian : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)

noncomputable def paperChiSqLaw (d : ℕ) : MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin d => paperStandardGaussian)

noncomputable def paperChiSqProb (d : ℕ) (s : Set ℝ) : ℝ :=
  ((paperChiSqLaw d) {x : Fin d → ℝ | (∑ i : Fin d, (x i) ^ 2) ∈ s}).toReal

def claim_1 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    paperChiSqProb d {y : ℝ | y ≥ (d : ℝ) * (1 - ε)⁻¹} ≤
      Real.exp (-(ε ^ 2 * (d : ℝ) / 4)) ∧
    paperChiSqProb d {y : ℝ | y ≤ (d : ℝ) * (1 - ε)} ≤
      Real.exp (-(ε ^ 2 * (d : ℝ) / 4))

end Audit.A10219s55
