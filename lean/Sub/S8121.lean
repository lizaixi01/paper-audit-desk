import Mathlib
import Audit.A1745

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8121

open Audit.A1745 Finset

theorem prove_claim_1 : Audit.A1745.claim_1 := by
  intro n edges a x _ _ _ e he
  let cost := edgeQuadratic a x
  have eq : graphQuadratic (edges.erase e) a x+cost e=graphQuadratic edges a x :=
    sum_erase_add edges cost he
  rw [←eq]
  unfold cost edgeQuadratic
  ring

end Sub.S8121
