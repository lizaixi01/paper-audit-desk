import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9235

open MeasureTheory Set
open Audit.A7667

theorem prove_claim_3 : Audit.A7667.claim_3 := by
  intro d D C T S _ _ _ hcons t ht μ hμ ν hν
  exact hcons μ hμ (t μ) (ht μ hμ) (t ν) (mem_univ (t ν))

end Sub.S9235
