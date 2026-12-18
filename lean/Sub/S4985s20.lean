import Audit.A4985
import Audit.A4985s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4985s20

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4985.claim_20 ↔ Audit.A4985s20.claim_1 := by
  constructor
  · intro h L _ _ r e q hr U hu x y
    have hu' : Audit.A4985.Neutral (Audit.A4985.High r) e U :=
      ⟨⟨⟨hu.mul, hu.comm, hu.assoc⟩, hu.inc⟩, hu.mem, hu.unit⟩
    exact congrFun (congrFun (h L r e q hr U hu') x) y
  · intro h L _ _ r e q hr U hu
    have hu' : Audit.A4985s20.Neutral (Audit.A4985s20.High r) e U :=
      ⟨⟨⟨hu.mul, hu.comm, hu.assoc⟩, hu.inc⟩, hu.mem, hu.unit⟩
    funext x y
    exact h L r e q hr U hu' x y

end Sub.S4985s20
