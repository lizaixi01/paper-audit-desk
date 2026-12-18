import Mathlib
import Audit.A3306
import Audit.A3306s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s31

open PowerSeries

private noncomputable def cubicValue (n : ℕ) : ℚ :=
  (Nat.factorial (3 * n) : ℚ) *
    coeff n (PowerSeries.mk (fun j : ℕ => (1 : ℚ) / (Nat.factorial (3 * j) : ℚ)))⁻¹


private theorem denominator_agrees :
    Audit.A3306.denL 3 Audit.A3306.unrestrictedL =
      PowerSeries.mk (fun j : ℕ => (1 : ℚ) / (Nat.factorial (3 * j) : ℚ)) := by
  unfold Audit.A3306.denL
  apply congrArg PowerSeries.mk
  funext j
  unfold Audit.A3306.acceptL Audit.A3306.unrestrictedL
  rw [if_pos (Or.inr rfl), Int.cast_one]

private theorem value_agrees (n : ℕ) : Audit.A3306.valL 3 Audit.A3306.unrestrictedL n = cubicValue n := by
  unfold Audit.A3306.valL Audit.A3306.coeffL cubicValue
  rw [denominator_agrees]

private theorem W_agrees (n : ℕ) : Audit.A3306.W (3 * n) = (cubicValue n).num := by
  unfold Audit.A3306.W Audit.A3306.fullL
  rw [if_pos (dvd_mul_right 3 n), Nat.mul_div_cancel_left n (Nat.zero_lt_succ 2)]
  unfold Audit.A3306.intL
  rw [value_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3306.claim_31 ↔ Audit.A3306s31.claim_1 := by
  unfold Audit.A3306.claim_31 Audit.A3306s31.claim_1
  constructor
  · intro first n
    obtain ⟨⟨z,hz⟩,hc⟩ := first n
    rw [value_agrees] at hz
    rw [W_agrees, hz, Rat.num_intCast] at hc
    exact ⟨z,hz,hc⟩
  · intro second n
    have h : ∃ z : ℤ, cubicValue n = (z : ℚ) ∧ z ≡ (-1 : ℤ) ^ n [ZMOD 9] := second n
    obtain ⟨z,hz,hc⟩ := h
    refine ⟨⟨z,(value_agrees n).trans hz⟩,?_⟩
    rw [W_agrees, hz, Rat.num_intCast]
    exact hc

end Sub.S3306s31
