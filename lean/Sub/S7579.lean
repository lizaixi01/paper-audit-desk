import Mathlib
import Audit.A4832
import Audit.A4832s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7579

open Audit.A4832 Audit.A4832s28

theorem cast_sum (G : Type) [Group G] [Fintype G] :
    mass G = ((orderSum G : ℚ) : ℝ) := by
  rw [mass, finsum_eq_sum_of_fintype, orderSum]
  push_cast
  simp only [one_div]

theorem cyclic_sum (n : ℕ) [NeZero n] : mass (Cn n) = ((cyclicSum n : ℚ) : ℝ) :=
  cast_sum (Cn n)

theorem ratio_cast (G : Type) [CommGroup G] [Fintype G] (n : ℕ) [NeZero n] (p : ℕ) :
    mass (Cn n) / mass G ≤ 1/((p:ℝ)-1) ↔
    cyclicSum n / orderSum G ≤ 1/((p:ℚ)-1) := by
  rw [cyclic_sum,cast_sum,← Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

theorem result_cast (p : ℕ) :
    1/((p:ℝ)-1) ≥ (2:ℝ)/3 ↔ (2:ℚ)/3 ≤ 1/((p:ℚ)-1) := by
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

theorem solution : Audit.A4832.claim_28 ↔ Audit.A4832s28.claim_1 := by
  constructor
  · intro h G inst ft n nn p card odd nc prime hl _
    have cop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
    have result := h G n p 0 n (by rwa [Nat.card_eq_fintype_card]) nc odd prime
      (by simp) cop ((ratio_cast G n p).mpr hl)
    apply (result_cast p).mp
    simpa using result
  · intro h G inst fin n p t l card nc odd prime dn _ hl
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at card
    letI : NeZero n := ⟨card ▸ Fintype.card_ne_zero⟩
    have ht : t = 0 := by
      by_contra ne
      have ev : 2 ∣ n := dn.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ne) l
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr ev)
    have hp := prime.1.two_le
    have h3 : 3 ≤ p := by
      by_contra bad
      have eq : p = 2 := by omega
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ prime.2.1))
    have hq : (1:ℚ)/((p:ℚ)-1) ≤ 2/3 := by
      have h3' : (3:ℚ) ≤ p := by exact_mod_cast h3
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hx := (ratio_cast G n p).mp hl
    have r := (result_cast p).mpr (h G n p card odd nc prime hx (hx.trans hq))
    simpa [ht] using r

end Sub.S7579
