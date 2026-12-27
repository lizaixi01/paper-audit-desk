import Audit.A9798
import Audit.A9798s1
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10053

theorem solution : Audit.A9798.claim_1 ↔ Audit.A9798s1.claim_1 := by
  constructor
  · intro h L _ _ q hc x y hxy
    exact (h L q (fun S hS => hc S hS.symm) x y hxy.symm).imp Eq.symm Eq.symm
  · intro h L _ _ q hc x y hxy
    exact (h L q (fun S hS => hc S hS.symm) x y hxy.symm).imp Eq.symm Eq.symm

end Sub.S10053
