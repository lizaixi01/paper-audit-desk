import Mathlib
import Audit.A3922
import Audit.A3922s97

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3922s97

open Finset

private theorem counts_agree {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (b : F) (j : ℕ) :
    Audit.A3922.numS j b D = Audit.A3922s97.countOfSum D b j := by
  unfold Audit.A3922.numS Audit.A3922s97.countOfSum
  rw [← Fintype.card_coe (Audit.A3922.subsetsS j b D), ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro U
  change U ∈ Audit.A3922.subsetsS j b D ↔ _
  unfold Audit.A3922.subsetsS
  rw [Finset.mem_filter, Finset.mem_powersetCard, and_assoc]


set_option maxHeartbeats 100000 in
theorem solution : Audit.A3922.claim_97 ↔ Audit.A3922s97.claim_1 := by
  unfold Audit.A3922.claim_97 Audit.A3922.listedSymmetryS Audit.A3922s97.claim_1
  constructor
  · intro h F _ _ _ b j
    rw [← counts_agree, ← counts_agree]
    exact h F b j.val j.isLt
  · intro h F _ _ _ b j hj
    change Audit.A3922.numS (j + 1) b (Audit.A3922.fullS F) =
      Audit.A3922.numS ((Fintype.card F - 1) - j + 1) b (Audit.A3922.fullS F)
    rw [counts_agree, counts_agree]
    exact h F b ⟨j,hj⟩

end Sub.S3922s97
