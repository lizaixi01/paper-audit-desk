import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9236

open MeasureTheory Set
open Audit.A7667

theorem prove_claim_1 : Audit.A7667.claim_1 := by
  intro d D C T S _ _ _
  constructor
  · intro h μ hμ t ht x
    exact h μ hμ t ht x (mem_univ x)
  · intro h μ hμ t ht x _
    exact h μ hμ ht x

end Sub.S9236
