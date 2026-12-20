import Mathlib
import Audit.A5225
import Audit.A5225s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5225s25

-- Revalidation of the structural proof in Sub.S8386 originally submitted by ysuny1172.
open Finset Audit.A5225

theorem originFilter (x : ℂ) :
    (∑ k ∈ range 0, ((3*0).choose (3*k+1):ℂ) * x^(3*k+1)) =
    (1/3:ℂ) * ∑ j ∈ range 3, omegaL^(2*j) * (1+omegaL^j)^(3*0) := by
  have u : omegaL^4=omegaL := by rw [pow_succ,omegaL_cube,one_mul]
  norm_num [sum_range_succ,u,omegaL_sq]
  rw [omegaL]
  ring

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5225.claim_25 ↔ Audit.A5225s25.claim_1 := by
  have root : Audit.A5225s25.cubeRoot = omegaL := rfl
  constructor
  · intro h n _ x
    simp only [root]
    exact h n x
  intro h n x
  rcases n.eq_zero_or_pos with rfl|p
  · exact originFilter x
  simpa only [root] using h n p x

end Sub.S5225s25
