import Mathlib
import Audit.A3416
import Audit.A3416s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3416s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3416.claim_7 ↔ Audit.A3416s7.claim_1 := by
  unfold Audit.A3416.claim_7 Audit.A3416s7.claim_1
  constructor
  · intro first p n hp hn E _ _ hE
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    letI : Fintype E := Fintype.ofFinite E
    exact first p n hn E (Nat.card_eq_fintype_card.symm.trans hE)
  · intro second p n hp hn E _ _ hE
    exact second p n hp.out hn E (Nat.card_eq_fintype_card.trans hE)

end Sub.S3416s7
