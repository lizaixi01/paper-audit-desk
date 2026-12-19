import Mathlib
import Audit.A4832
import Audit.A4832s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s1

set_option maxHeartbeats 100000 in
theorem mass_cast (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = (Audit.A4832s1.orderSum G : ℝ) := by
  unfold Audit.A4832.mass Audit.A4832s1.orderSum
  rw [finsum_eq_sum_of_fintype]
  push_cast
  simp only [one_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_1 ↔ Audit.A4832s1.claim_1 := by
  unfold Audit.A4832.claim_1 Audit.A4832s1.claim_1
  constructor
  · intro h G _ _ n hn hc
    obtain ⟨hle,heq⟩ := h G n (Nat.card_eq_fintype_card.trans hc)
    unfold Audit.A4832.Cn at hle heq
    rw [mass_cast G,mass_cast (Multiplicative (ZMod n))] at hle heq
    unfold Audit.A4832s1.cyclicSum
    exact ⟨by exact_mod_cast hle, ⟨fun hh => heq.mp (by exact_mod_cast hh),fun hh => by exact_mod_cast heq.mpr hh⟩⟩
  · intro h G _ _ n hc
    letI := Fintype.ofFinite G
    have hc' : Fintype.card G = n := Nat.card_eq_fintype_card.symm.trans hc
    letI : NeZero n := ⟨hc' ▸ Fintype.card_ne_zero⟩
    obtain ⟨hle,heq⟩ := h G n hc'
    unfold Audit.A4832s1.cyclicSum at hle heq
    unfold Audit.A4832.Cn
    rw [mass_cast G,mass_cast (Multiplicative (ZMod n))]
    exact ⟨by exact_mod_cast hle, ⟨fun hh => heq.mp (by exact_mod_cast hh),fun hh => by exact_mod_cast heq.mpr hh⟩⟩

end Sub.S4832s1
