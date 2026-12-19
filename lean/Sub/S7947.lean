import Mathlib
import Audit.A4118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7947

-- The neighbors in the printed statement are exactly the relational
-- image used by the finite form of Hall's marriage theorem in Mathlib.
theorem prove_claim_1 : Audit.A4118.claim_1 := by
  intro L R _ _ _ _ _ r _
  exact (Fintype.all_card_le_filter_rel_iff_exists_injective r).symm

end Sub.S7947
