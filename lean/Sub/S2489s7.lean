import Mathlib
import Audit.A2489
import Audit.A2489s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2489s7

set_option maxHeartbeats 100000 in
private theorem same_trinomial {K : Type} [Field K] (q m k : ℕ)
    (hq : IsPrimePow q) (hk : 0 < k) :
    (fun x : K => x + x ^ (k * q ^ (m / 2) - (k - 1)) +
      x ^ ((k + 1 : ℤ) - (k : ℤ) * (q ^ (m / 2) : ℤ))) =
    Audit.A2489s7.printedTrinomial (K := K) q m k := by
  have hbound : k - 1 ≤ k * q ^ (m / 2) :=
    (Nat.sub_le k 1).trans (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have hexp : ((k * q ^ (m / 2) - (k - 1) : ℕ) : ℤ) =
      (k : ℤ) * (q ^ (m / 2) : ℕ) - ((k : ℤ) - 1) := by
    rw [Nat.cast_sub hbound, Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_mul, Nat.cast_one]
  funext x
  unfold Audit.A2489s7.printedTrinomial
  rw [← zpow_natCast x (k * q ^ (m / 2) - (k - 1)), hexp, Nat.cast_pow]

private theorem same_condition (q m k : ℕ) :
    (4 ∣ m ∨ q % 3 = 1 ∨ (m % 4 = 2 ∧ q % 3 = 2 ∧
      (q ^ (m / 2) + 1).factorization 3 ≤ k.factorization 3)) ↔
    (m % 4 = 0 ∨ q % 3 = 1 ∨ (m % 4 = 2 ∧ q % 3 = 2 ∧
      multiplicity 3 (q ^ (m / 2) + 1) ≤ multiplicity 3 k)) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.factorization_def _ Nat.prime_three,
    Nat.factorization_def _ Nat.prime_three]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2489.claim_7 ↔ Audit.A2489s7.claim_1 := by
  unfold Audit.A2489.claim_7 Audit.A2489s7.claim_1
  constructor
  · intro h K _ _ q m k hq hd hm he hk hc
    have aligned := h k q m hk hq hd hm he K hc
    rw [same_trinomial q m k hq hk] at aligned
    exact aligned.trans (same_condition q m k)
  · intro h k q m hk hq hd hm he K _ _ hc
    rw [same_trinomial q m k hq hk]
    exact (h K q m k hq hd hm he hk hc).trans (same_condition q m k).symm

end Sub.S2489s7
