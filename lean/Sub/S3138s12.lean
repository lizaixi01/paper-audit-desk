import Mathlib
import Audit.A3138
import Audit.A3138s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s12

open scoped Classical BigOperators

theorem solution : Audit.A3138.claim_12 ↔ Audit.A3138s12.claim_1 := by
  constructor
  · intro h D d
    refine ⟨(D : ℝ) * (d : ℝ), by positivity, ?_⟩
    intro M R _ P A hM hcard hdeg hP
    have hb := h R D d P hdeg hP A (M : ℝ) (by exact_mod_cast hM)
      (fun i => by exact_mod_cast hcard i)
    have heq : Audit.A3138s12.zeroAvg P A =
        (((Fintype.piFinset A).filter
          (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ) := by
      classical
      unfold Audit.A3138s12.zeroAvg
      rw [Finset.sum_boole]
      congr 1
      simp [Finset.card_pi]
    rw [heq]
    have hmain : (((Fintype.piFinset A).filter
          (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ) ≤ ((D : ℝ) * (d : ℝ)) / (M : ℝ) := hb
    constructor
    · push_cast
      exact hmain
    · refine hmain.trans (le_of_eq ?_)
      push_cast
      rw [div_eq_mul_inv, one_div, mul_comm]
  · intro h R _ D d P hdeg hP A M hM hcard
    let n : ℕ := ⌈M⌉₊
    have hn : M ≤ (n : ℝ) := Nat.le_ceil M
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hM hn
    have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
    obtain ⟨C, hC, hb⟩ := h D d
    have hb' := hb n R P A hn_pos (fun i => Nat.ceil_le.mpr (hcard i)) hdeg hP
    have heq : Audit.A3138s12.zeroAvg P A =
        (((Fintype.piFinset A).filter
          (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ) := by
      classical
      unfold Audit.A3138s12.zeroAvg
      rw [Finset.sum_boole]
      congr 1
      simp [Finset.card_pi]
    rw [heq] at hb'
    calc
      (((Fintype.piFinset A).filter
          (fun x => MvPolynomial.eval x P = 0)).card : ℝ) /
        ((Fintype.piFinset A).card : ℝ)
          ≤ (D * d : ℝ) / (n : ℝ) := hb'.1
      _ ≤ (D * d : ℝ) / M := by
        apply div_le_div_of_nonneg_left (by positivity) hM hn
      _ = ((D : ℝ) * (d : ℝ)) / M := by push_cast; ring

end Sub.S3138s12
