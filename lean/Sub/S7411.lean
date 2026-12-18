import Mathlib
import Audit.A2002

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7411

theorem solution : Audit.A2002.claim_2 := by
  unfold Audit.A2002.claim_2
  intro x₁ y₁ x₂ y₂ t h1 h2 hne ht0 ht1
  unfold Audit.A2002.inDisk at h1 h2
  have hpos : 0 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    rcases hne with h | h
    · have h' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h
      have hne2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 h'
      have hsq : 0 < (x₁ - x₂) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne2)
      nlinarith [sq_nonneg (y₁ - y₂)]
    · have h' : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr h
      have hne2 : (y₁ - y₂) ^ 2 ≠ 0 := pow_ne_zero 2 h'
      have hsq : 0 < (y₁ - y₂) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne2)
      nlinarith [sq_nonneg (x₁ - x₂)]
  have ht1' : 0 < 1 - t := by linarith
  have hA : (1 - t) * (x₁ ^ 2 + y₁ ^ 2) ≤ (1 - t) * 1 :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt ht1')
  have hB : t * (x₂ ^ 2 + y₂ ^ 2) ≤ t * 1 :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt ht0)
  have hC : 0 < t * (1 - t) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :=
    mul_pos (mul_pos ht0 ht1') hpos
  have key : ((1 - t) * x₁ + t * x₂) ^ 2 + ((1 - t) * y₁ + t * y₂) ^ 2
      = (1 - t) * (x₁ ^ 2 + y₁ ^ 2) + t * (x₂ ^ 2 + y₂ ^ 2)
        - t * (1 - t) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by ring
  rw [key]
  nlinarith [hA, hB, hC]

end Sub.S7411
