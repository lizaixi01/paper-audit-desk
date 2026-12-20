import Mathlib
import Audit.A3636
import Audit.A3636s73

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s73

open scoped BigOperators

theorem solution : Audit.A3636.claim_73 ↔ Audit.A3636s73.claim_1 := by
  unfold Audit.A3636.claim_73 Audit.A3636s73.claim_1
  have eq (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
      Audit.A3636.sgL (Audit.A3636.sgU A) + Audit.A3636.sgL (-Audit.A3636.sgU A) =
      (Audit.A3636s73.degree A - Audit.A3636s73.unsigned A) +
      (Audit.A3636s73.degree A + Audit.A3636s73.unsigned A) := by
    unfold Audit.A3636.sgL
    rw [(Audit.A3636.sgUD (Audit.A3636.sgU A)).2, (Audit.A3636.sgUD A).1, sub_neg_eq_add]
    rfl
  constructor
  · intro h V FV DV A ha
    rw [← eq]
    exact h V A ha
  · intro h V FV DV A ha
    rw [eq]
    exact h V A ha

end Sub.S3636s73
