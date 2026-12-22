import Mathlib
import Audit.A1864

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9387

open Audit.A1864

theorem prove_claim_2 : claim_2 := by
  intro z E hE hle
  have hpos : (0 : ℝ) < 1 + E ^ 2 := by positivity
  have hz : z = E / (1 + E ^ 2) := by
    rw [eq_div_iff hpos.ne']
    exact hE.symm
  have hsq : 1 - 4 * z ^ 2 = ((1 - E ^ 2) / (1 + E ^ 2)) ^ 2 := by
    rw [hz]
    field_simp
    ring
  rw [hsq, Real.sqrt_sq]
  positivity

end Sub.S9387
