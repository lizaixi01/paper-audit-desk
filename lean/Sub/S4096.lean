import Mathlib
import Audit.A3232

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4096

/-- At length four the printed right side is strictly between two and three,
whereas a number of symmetry classes must be a natural number. -/
theorem refute_claim_23 : ¬ Audit.A3232.claim_23 := by
  intro h
  have he := h 4 (by decide)
  let z : ℝ := (4 - 1 : ℝ) / 2 - 2 + ((4 % 2 : ℕ) : ℝ)
  have hz : z < 0 := by norm_num [z]
  have hp : 0 < (2 : ℝ) ^ z := Real.rpow_pos_of_pos (by norm_num) _
  have hl : (2 : ℝ) ^ z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hz
  have he' : (Audit.A3232.numSymClasses 4 : ℝ) = 2 + (2 : ℝ) ^ z := by
    rw [he]
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num,
      Real.rpow_one]
  have lo : 2 < Audit.A3232.numSymClasses 4 := by
    exact_mod_cast (show (2 : ℝ) < (Audit.A3232.numSymClasses 4 : ℝ) by linarith only [he', hp])
  have hi : Audit.A3232.numSymClasses 4 < 3 := by
    exact_mod_cast (show (Audit.A3232.numSymClasses 4 : ℝ) < 3 by linarith only [he', hl])
  omega

end Sub.S4096
