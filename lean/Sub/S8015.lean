import Mathlib
import Audit.A1868

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8015

open Audit.A1868

-- Repeated levels still occur with their full multiplicities among the
-- arrangements, since equal-level elements of an antichain are distinct.
theorem prove_claim_1 : Audit.A1868.claim_1 := by
  unfold claim_1
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem prove_claim_2 : Audit.A1868.claim_2 := by
  have hs : sortingPolynomial [0,0,1,1,2,2] = [8,64,216,192,240,0,0] := by
    decide +kernel
  unfold claim_2
  rw [hs]
  decide +kernel

end Sub.S8015
