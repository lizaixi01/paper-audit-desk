import Mathlib
import Audit.A10232
import Audit.A10232s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s49

set_option maxHeartbeats 30000 in
theorem solution : Audit.A10232.claim_49 ↔ Audit.A10232s49.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A10232.claim_49, Audit.A10232s49.claim_1]; rfl)
  | (simp only [Audit.A10232.claim_49, Audit.A10232s49.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A10232.claim_49, Audit.A10232s49.claim_1, Audit.A10232s49.samples_per_radial_line, Audit.A10232s49.number_of_radial_lines, Audit.A10232s49.number_of_observations, Audit.A10232s49.number_of_coefficients, Audit.A10232s49.missing_coefficients, Audit.A10232s49.missing_percentage]; rfl)
  | (simp only [Audit.A10232.claim_49, Audit.A10232s49.claim_1, Audit.A10232s49.samples_per_radial_line, Audit.A10232s49.number_of_radial_lines, Audit.A10232s49.number_of_observations, Audit.A10232s49.number_of_coefficients, Audit.A10232s49.missing_coefficients, Audit.A10232s49.missing_percentage]; first | rfl | tauto)
  | (simp [Audit.A10232.claim_49, Audit.A10232s49.claim_1, Audit.A10232s49.samples_per_radial_line, Audit.A10232s49.number_of_radial_lines, Audit.A10232s49.number_of_observations, Audit.A10232s49.number_of_coefficients, Audit.A10232s49.missing_coefficients, Audit.A10232s49.missing_percentage]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S10232s49
