import Mathlib
import Audit.A4832
import Audit.A4832s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7576

open Audit.A4832 Audit.A4832s1

theorem cast_sum (G : Type) [Group G] [Fintype G] :
    mass G = ((orderSum G : ℚ) : ℝ) := by
  rw [mass, finsum_eq_sum_of_fintype, orderSum]
  push_cast
  simp only [one_div]

theorem cyclic_sum (n : ℕ) [NeZero n] : mass (Cn n) = ((cyclicSum n : ℚ) : ℝ) :=
  cast_sum (Cn n)

theorem solution : Audit.A4832.claim_1 ↔ Audit.A4832s1.claim_1 := by
  constructor
  · intro h G inst ft n nn card
    have e := h G n (by rwa [Nat.card_eq_fintype_card])
    rw [cyclic_sum,cast_sum,Rat.cast_le,Rat.cast_inj] at e
    exact e
  · intro h G inst fin n card
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at card
    letI : NeZero n := ⟨card ▸ Fintype.card_ne_zero⟩
    rw [cyclic_sum,cast_sum,Rat.cast_le,Rat.cast_inj]
    exact h G n card

end Sub.S7576
