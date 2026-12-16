import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4283s1

open ProbabilityTheory

noncomputable def gueOffDiagLaw : MeasureTheory.Measure ℝ :=
  gaussianReal 0 ⟨1 / 2, by norm_num⟩

noncomputable def gueDiagLaw : MeasureTheory.Measure ℝ :=
  gaussianReal 0 1

def claim_1 : Prop :=
  (∫ x : ℝ, x ∂gueOffDiagLaw) = 0 ∧
  variance id gueOffDiagLaw = 1 / 2 ∧
  (∫ x : ℝ, x ∂gueDiagLaw) = 0 ∧
  variance id gueDiagLaw = 1

end Audit.A4283s1
