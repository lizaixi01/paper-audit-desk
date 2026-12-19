import Mathlib
import Audit.A1740

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8225

open Audit.A1740

-- Figure 2, with keys indexed in the order of the nine-column table.
-- The rows below retain the depths so that the weights and both
-- objective values can be checked independently.
theorem firstRows : depths pictureA 1 =
    [(1,1),(0,2),(3,3),(5,3),(7,2),(6,3),(8,3)] := by decide
theorem secondRows : depths pictureB 1 =
    [(1,1),(0,2),(3,3),(4,2),(6,3),(5,4),(8,3)] := by decide

theorem prove_claim_1 : Audit.A1740.claim_1 := by
  have valid : splitValid pictureA = true ∧ splitValid pictureB = true := by decide
  refine ⟨valid.1,valid.2,?_⟩
  unfold missingKeys treeCost weightTotal picturedKeys
  rw [firstRows,secondRows]
  decide

end Sub.S8225
