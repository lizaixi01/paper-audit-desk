import Mathlib
import Audit.A4832
import Audit.A4832s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7577

open Audit.A4832 Audit.A4832s6

theorem cast_sum (G : Type) [Group G] [Fintype G] :
    mass G = ((orderSum G : ℚ) : ℝ) := by
  rw [mass, finsum_eq_sum_of_fintype, orderSum]
  push_cast
  simp only [one_div]

theorem cyclic_sum (n : ℕ) [NeZero n] : mass (Cn n) = ((cyclicSum n : ℚ) : ℝ) :=
  cast_sum (Cn n)

theorem scale_lt (G : Type) [CommGroup G] [Fintype G] (n : ℕ) [NeZero n] (p : ℕ) :
    (mass (Cn n) > 1/((p:ℝ)-1)*mass G) ↔
    (1/((p:ℚ)-1))*orderSum G < cyclicSum n := by
  rw [cyclic_sum,cast_sum,← Rat.cast_lt (K:=ℝ)]
  push_cast
  rfl

theorem solution : Audit.A4832.claim_6 ↔ Audit.A4832s6.claim_1 := by
  constructor
  · intro h G inst ft n nn p card odd nc prime
    exact (scale_lt G n p).mp (h G n p (by rwa [Nat.card_eq_fintype_card]) nc odd prime)
  · intro h G inst fin n p card nc odd prime
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at card
    letI : NeZero n := ⟨card ▸ Fintype.card_ne_zero⟩
    exact (scale_lt G n p).mpr (h G n p card odd nc prime)

end Sub.S7577
