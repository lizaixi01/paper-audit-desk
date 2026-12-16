import Mathlib
import Audit.A2908
import Audit.A2908s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s16

theorem solution : Audit.A2908.claim_16 ↔ Audit.A2908s16.claim_1 := by
  have hy1 : ∀ n k : ℕ, Audit.A2908.y1 n k 1 = (Audit.A2908s16.yOne n k : ℂ) := by
    intro n k
    rw [Audit.A2908.y1_eq_sum]
    simp only [Audit.A2908s16.yOne, one_pow, mul_one]
    push_cast
    rfl
  have hy2 : ∀ n k : ℕ, Audit.A2908.y2 n k 1 = (Audit.A2908s16.yTwo n k : ℂ) := by
    intro n k
    rw [Audit.A2908.y2_eq_sum n k 1 one_ne_zero]
    simp only [Audit.A2908s16.yTwo, one_zpow, mul_one]
    push_cast
    rfl
  have heq : ∀ n k : ℕ,
      (Audit.A2908.y1 n (2 * k) 1 =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (Nat.choose n (2 * j) : ℂ) * (k : ℂ) ^ (n - 2 * j) * Audit.A2908.y2 j k 1) ↔
      (Audit.A2908s16.yOne n (2 * k) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (Nat.choose n (2 * j) : ℚ) * (k : ℚ) ^ (n - 2 * j) * Audit.A2908s16.yTwo j k) := by
    intro n k
    rw [hy1]
    simp_rw [hy2]
    have hrhs :
        (∑ j ∈ Finset.range (n / 2 + 1),
          (Nat.choose n (2 * j) : ℂ) * (k : ℂ) ^ (n - 2 * j) * (Audit.A2908s16.yTwo j k : ℂ)) =
        ((∑ j ∈ Finset.range (n / 2 + 1),
          (Nat.choose n (2 * j) : ℚ) * (k : ℚ) ^ (n - 2 * j) * Audit.A2908s16.yTwo j k : ℚ) : ℂ) := by
      push_cast
      rfl
    rw [hrhs]
    exact Rat.cast_inj
  unfold Audit.A2908.claim_16 Audit.A2908s16.claim_1
  constructor
  · intro h n k
    exact (heq n k).mp (h n k)
  · intro h n k
    exact (heq n k).mpr (h n k)

end Sub.S2908s16
