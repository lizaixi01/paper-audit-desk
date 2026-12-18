import Audit.A1893
import Audit.A1893s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1893s2

theorem rhs_eq (m : ℕ) : Audit.A1893.secondPrintedSum m = Audit.A1893s2.printedRhs m := by
  unfold Audit.A1893.secondPrintedSum Audit.A1893s2.printedRhs
  rw [List.map_map] <;> rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1893.claim_2 ↔ Audit.A1893s2.claim_1 := by
  unfold Audit.A1893.claim_2 Audit.A1893s2.claim_1
  constructor
  · intro h m hm
    exact (rhs_eq m).symm.trans (h m hm).symm
  · intro h m hm
    exact (h m hm).symm.trans (rhs_eq m).symm

end Sub.S1893s2
