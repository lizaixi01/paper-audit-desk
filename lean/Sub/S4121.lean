import Mathlib.Tactic.Ring
import Audit.A1855

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4121

open Audit.A1855

private theorem circuit_bound (u v t : ℝ) (h : u*v = t^2) :
    0 ≤ u^2 + 16*v^2 + 400 - 100*t := by
  linarith only [h, sq_nonneg (u - 4*v), sq_nonneg (4*t - 25)]

theorem prove_claim_3 : Audit.A1855.claim_3 := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · unfold examplePolynomial firstCircuit secondCircuit
    ring
  · unfold firstCircuit
    have h := circuit_bound (x^2) (x^2*y^2) (x^2*y) (by ring)
    linarith only [h, sq_nonneg (x^2*y^2)]
  · unfold secondCircuit
    have h := circuit_bound (y^2) (x^2*y^2) (x*y^2) (by ring)
    linarith only [h, sq_nonneg (x^2*y^2), sq_nonneg (y^2)]

end Sub.S4121
