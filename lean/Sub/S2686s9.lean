import Mathlib
import Audit.A2686
import Audit.A2686s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s9

theorem solution : Audit.A2686.claim_9 ↔ Audit.A2686s9.claim_1 := by
  unfold Audit.A2686.claim_9 Audit.A2686s9.claim_1
  dsimp only
  have h : ∀ q : ℕ, 2 ≤ q →
      (((q : ℚ) ^ 4) / 2 + (q : ℚ) ≤ (q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (q : ℚ) + 1) ↔
        (q : ℝ) ^ (4 : ℕ) / 2 + (q : ℝ) ≤ ((q ^ 2 * (q ^ 2 - q + 1) : ℕ) : ℝ)) := by
    intro q hq
    have hq2 : q ≤ q ^ 2 := by
      calc q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * q := Nat.mul_le_mul_left q (Nat.le_trans (Nat.le_succ 1) hq)
        _ = q ^ 2 := (sq q).symm
    have hcast : ((q ^ 2 * (q ^ 2 - q + 1) : ℕ) : ℚ) =
        (q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (q : ℚ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq2, Nat.cast_pow, Nat.cast_one]
    rw [← hcast]
    constructor
    · intro hl
      have hl' : ((((q : ℚ) ^ 4) / 2 + (q : ℚ) : ℚ) : ℝ) ≤
          (((q ^ 2 * (q ^ 2 - q + 1) : ℕ) : ℚ) : ℝ) := Rat.cast_le.mpr hl
      push_cast at hl' ⊢
      exact hl'
    · intro hr
      have hr' : ((((q : ℚ) ^ 4) / 2 + (q : ℚ) : ℚ) : ℝ) ≤
          (((q ^ 2 * (q ^ 2 - q + 1) : ℕ) : ℚ) : ℝ) := by
        push_cast at hr ⊢
        exact hr
      exact Rat.cast_le.mp hr'
  exact ⟨fun H q hq => (h q hq).mp (H q hq), fun H q hq => (h q hq).mpr (H q hq)⟩

end Sub.S2686s9
