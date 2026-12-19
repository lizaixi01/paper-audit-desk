import Mathlib
import Audit.A1762

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8120

open Audit.A1762 Finset

theorem prove_claim_1 : Audit.A1762.claim_1 := by
  intro m points weights other distinct
  have invertible : IsUnit (Matrix.vandermonde points) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct))
  constructor
  · intro eq
    apply Matrix.vecMul_injective_of_isUnit invertible
    funext k
    simpa only [Matrix.vecMul,dotProduct,Matrix.vandermonde_apply,momentOf] using eq k
  · intro eq k
    rw [eq]

end Sub.S8120
