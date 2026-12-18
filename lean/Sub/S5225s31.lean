import Mathlib
import Audit.A5225
import Audit.A5225s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5225s31

open PowerSeries

private noncomputable def cubicValue (n : ℕ) : ℚ :=
  (Nat.factorial (3 * n) : ℚ) *
    coeff n (PowerSeries.mk (fun j : ℕ => (1 : ℚ) / (Nat.factorial (3 * j) : ℚ)))⁻¹


private theorem denominator_agrees :
    Audit.A5225.denL 3 Audit.A5225.unrestrictedL =
      PowerSeries.mk (fun j : ℕ => (1 : ℚ) / (Nat.factorial (3 * j) : ℚ)) := by
  unfold Audit.A5225.denL
  apply congrArg PowerSeries.mk
  funext j
  unfold Audit.A5225.acceptL Audit.A5225.unrestrictedL
  rw [if_pos (Or.inr rfl), Int.cast_one]

private theorem value_agrees (n : ℕ) : Audit.A5225.valL 3 Audit.A5225.unrestrictedL n = cubicValue n := by
  unfold Audit.A5225.valL Audit.A5225.coeffL cubicValue
  rw [denominator_agrees]

private theorem W_agrees (n : ℕ) : Audit.A5225.W (3 * n) = (cubicValue n).num := by
  unfold Audit.A5225.W Audit.A5225.fullL
  rw [if_pos (dvd_mul_right 3 n), Nat.mul_div_cancel_left n (Nat.zero_lt_succ 2)]
  unfold Audit.A5225.intL
  rw [value_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5225.claim_31 ↔ Audit.A5225s31.claim_1 := by
  unfold Audit.A5225.claim_31 Audit.A5225s31.claim_1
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

end Sub.S5225s31
