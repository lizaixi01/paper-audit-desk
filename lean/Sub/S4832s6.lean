import Mathlib
import Audit.A4832
import Audit.A4832s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s6

set_option maxHeartbeats 100000 in
theorem massCast6 (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = (Audit.A4832s6.orderSum G : ℝ) := by
  unfold Audit.A4832.mass Audit.A4832s6.orderSum
  rw [finsum_eq_sum_of_fintype]
  push_cast
  simp only [one_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_6 ↔ Audit.A4832s6.claim_1 := by
  unfold Audit.A4832.claim_6 Audit.A4832s6.claim_1 Audit.A4832.greatestFactor Audit.A4832s6.greatestPrime
  constructor
  · intro h G _ _ n hn p hc ho hnc hp
    have ht := h G n p ((Nat.card_eq_fintype_card).trans hc) hnc ho hp
    unfold Audit.A4832s6.cyclicSum
    rw [massCast6 G, massCast6 (Multiplicative (ZMod n))] at ht
    exact_mod_cast ht
  · intro h G _ _ n p hc hnc ho hp
    letI := Fintype.ofFinite G
    have hc' : Fintype.card G = n := Nat.card_eq_fintype_card.symm.trans hc
    letI : NeZero n := ⟨by
      rw [← hc']
      exact Fintype.card_ne_zero⟩
    have ht := h G n p hc' ho hnc hp
    unfold Audit.A4832s6.cyclicSum at ht
    rw [massCast6 G, massCast6 (Multiplicative (ZMod n))]
    exact_mod_cast ht

end Sub.S4832s6
