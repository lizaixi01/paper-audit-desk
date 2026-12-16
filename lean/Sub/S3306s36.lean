import Mathlib
import Audit.A3306
import Audit.A3306s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s36

theorem solution : Audit.A3306.claim_36 ↔ Audit.A3306s36.claim_1 := by
  have hpow : ∀ k : ℕ, (-1 : ℚ) ^ ((k : ℤ) - 1) = -(-1 : ℚ) ^ k := by
    intro k
    cases k with
    | zero => norm_num
    | succ k =>
      have he : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
      rw [he, zpow_natCast, pow_succ]
      ring
  have h27 : ∀ q : ℕ, (-27 : ℚ) ^ q = (-1 : ℚ) ^ q * (3 : ℚ) ^ (3 * q) := by
    intro q
    rw [show (-27 : ℚ) = (-1 : ℚ) * (3 : ℚ) ^ 3 by norm_num, mul_pow, ← pow_mul]
  have hsumOdd : ∀ q : ℕ,
      (∑ k ∈ Finset.range (2 * q + 1 + 1),
        (Nat.choose (3 * (2 * q + 1) + 1) (3 * k + 1) : ℚ) * (-1 : ℚ) ^ ((k : ℤ) - 1)) =
      ((-Audit.A3306.stepsL 3 1 (3 * (2 * q + 1) + 1) : ℤ) : ℚ) := by
    intro q
    unfold Audit.A3306.stepsL
    have hr : (3 * (2 * q + 1) + 1) / 3 + 1 = 2 * q + 1 + 1 := by omega
    rw [hr]
    push_cast
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hpow k]
    push_cast
    ring
  have hsumEven : ∀ q : ℕ,
      (∑ k ∈ Finset.range (2 * q + 1),
        (Nat.choose (3 * (2 * q) + 1) (3 * k + 1) : ℚ) * (-1 : ℚ) ^ ((k : ℤ) - 1)) =
      ((-Audit.A3306.stepsL 3 1 (3 * (2 * q) + 1) : ℤ) : ℚ) := by
    intro q
    unfold Audit.A3306.stepsL
    have hr : (3 * (2 * q) + 1) / 3 + 1 = 2 * q + 1 := by omega
    rw [hr]
    push_cast
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hpow k]
    push_cast
    ring
  have hoddR : ∀ q : ℕ,
      (-1 : ℚ) ^ ((((2 * q + 1 : ℕ) : ℤ) - 1) / 2) *
        (3 : ℚ) ^ ((3 * (((2 * q + 1 : ℕ) : ℤ)) - 1) / 2) =
      ((3 * (-27 : ℤ) ^ q : ℤ) : ℚ) := by
    intro q
    have e1 : ((((2 * q + 1 : ℕ) : ℤ) - 1) / 2) = ((q : ℕ) : ℤ) := by
      push_cast
      omega
    have e2 : ((3 * (((2 * q + 1 : ℕ) : ℤ)) - 1) / 2) = (((3 * q + 1 : ℕ)) : ℤ) := by
      push_cast
      omega
    rw [e1, e2, zpow_natCast, zpow_natCast]
    push_cast
    rw [h27 q, pow_succ]
    ring
  have hevenR : ∀ q : ℕ,
      (-1 : ℚ) ^ ((((2 * q : ℕ) : ℤ) / 2) + 1) *
        (3 : ℚ) ^ ((3 * (((2 * q : ℕ) : ℤ))) / 2) =
      ((-(-27 : ℤ) ^ q : ℤ) : ℚ) := by
    intro q
    have e1 : ((((2 * q : ℕ) : ℤ) / 2) + 1) = (((q + 1 : ℕ)) : ℤ) := by
      push_cast
      omega
    have e2 : ((3 * (((2 * q : ℕ) : ℤ))) / 2) = (((3 * q : ℕ)) : ℤ) := by
      push_cast
      omega
    rw [e1, e2, zpow_natCast, zpow_natCast]
    push_cast
    rw [h27 q, pow_succ]
    ring
  constructor
  · intro h n
    refine ⟨?_, ?_⟩
    · intro ho
      obtain ⟨q, rfl⟩ := ho
      have hq := (h q).1
      rw [hsumOdd q, hoddR q]
      exact_mod_cast hq
    · intro he
      obtain ⟨q, rfl⟩ := he
      rw [← two_mul q]
      have hq := (h q).2
      rw [hsumEven q, hevenR q]
      exact_mod_cast hq
  · intro h q
    constructor
    · have hq := (h (2 * q + 1)).1 ⟨q, rfl⟩
      rw [hsumOdd q, hoddR q] at hq
      exact_mod_cast hq
    · have hq := (h (2 * q)).2 ⟨q, by ring⟩
      rw [hsumEven q, hevenR q] at hq
      exact_mod_cast hq

end Sub.S3306s36
