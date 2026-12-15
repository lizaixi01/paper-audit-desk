import Mathlib
import Audit.A2214
import Audit.A2214s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2214s1

theorem solution : Audit.A2214.claim_1 ↔ Audit.A2214s1.claim_1 := by
  constructor
  · intro h
    ext n
    have hn := h n
    simpa only [
      Audit.A2214.aperyH, Audit.A2214.semigroupH,
      Audit.A2214s1.aperySet, Audit.A2214s1.generated581112,
      Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false, false_or, Set.mem_insert_iff, Set.mem_singleton_iff
    ] using hn.symm
  · intro h
    intro n
    have hn := Set.ext_iff.mp h n
    simpa only [
      Audit.A2214.aperyH, Audit.A2214.semigroupH,
      Audit.A2214s1.aperySet, Audit.A2214s1.generated581112,
      Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false, false_or, Set.mem_insert_iff, Set.mem_singleton_iff
    ] using hn.symm

end Sub.S2214s1
