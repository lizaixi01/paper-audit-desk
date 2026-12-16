import Mathlib
import Audit.A3244
import Audit.A3244s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s40

theorem solution : Audit.A3244.claim_40 ↔ Audit.A3244s40.claim_1 := by
  have hs2 : Audit.A3244.D3L ^ 2 = -3 := by
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp [Audit.A3244.D3L, mul_pow, ← Complex.ofReal_pow, hsqrt]
  have hsum : Audit.A3244.omegaL ^ 2 + Audit.A3244.omegaL + 1 = 0 := by
    unfold Audit.A3244.omegaL
    linear_combination (1 / 4 : ℂ) * hs2
  have hcube : Audit.A3244.omegaL ^ 3 = 1 := by
    linear_combination (Audit.A3244.omegaL - 1) * hsum
  have hfour : Audit.A3244.omegaL ^ 4 = Audit.A3244.omegaL := by
    linear_combination Audit.A3244.omegaL * hcube
  have hseq : Audit.A3244.D3L = Audit.A3244.omegaL - Audit.A3244.omegaL ^ 2 := by
    unfold Audit.A3244.omegaL
    linear_combination (1 / 4 : ℂ) * hs2
  have hsq1 : (1 - Audit.A3244.omegaL) ^ 2 = -3 * Audit.A3244.omegaL := by
    linear_combination hsum
  have hsq2 : (1 - Audit.A3244.omegaL ^ 2) ^ 2 = -3 * Audit.A3244.omegaL ^ 2 := by
    linear_combination hsum + Audit.A3244.omegaL * hcube
  have h1w : 1 + Audit.A3244.omegaL = -Audit.A3244.omegaL ^ 2 := by
    linear_combination hsum
  have h1w2 : 1 + Audit.A3244.omegaL ^ 2 = -Audit.A3244.omegaL := by
    linear_combination hsum
  have h1w3 : (1 + Audit.A3244.omegaL) ^ 3 = -1 := by
    rw [h1w]
    linear_combination (-(Audit.A3244.omegaL ^ 3 + 1)) * hcube
  have h1w23 : (1 + Audit.A3244.omegaL ^ 2) ^ 3 = -1 := by
    rw [h1w2]
    linear_combination -hcube
  have hwceq : Audit.A3244s40.ωc = Audit.A3244.omegaL := by
    apply Complex.ext <;>
      simp [Audit.A3244s40.ωc, Audit.A3244.omegaL, Audit.A3244.D3L] <;> ring
  have hse : Audit.A3244s40.s3 = Audit.A3244.D3L := by
    unfold Audit.A3244s40.s3 Audit.A3244.D3L
    ring
  unfold Audit.A3244.claim_40 Audit.A3244s40.claim_1
  constructor
  · intro hA n hn
    obtain ⟨_, h2, h3⟩ := hA 0
    have h3p : -8 * (Audit.A3244.stepsL 3 2 (3 * 0 + 2) : ℂ) = -8 := by
      linear_combination h3 + 8 * hsum
    have h2p : -8 * (Audit.A3244.stepsL 3 2 (3 * 0 + 2) : ℂ) = 16 := by
      linear_combination h2 - (8 / 3 : ℂ) * Audit.A3244.omegaL ^ 2 * hsq1 -
        (8 / 3 : ℂ) * Audit.A3244.omegaL * hsq2 + 16 * hcube
    have h10 : (1 : ℂ) = 0 := by
      linear_combination (-1 / 24 : ℂ) * h2p + (1 / 24 : ℂ) * h3p
    have hall : ∀ a b : ℂ, a = b := by
      intro a b
      linear_combination (a - b) * h10
    refine ⟨hall _ _, hall _ _, hall _ _, hall _ _, hall _ _⟩
  · intro hB n
    have hb := hB 1 (by norm_num)
    obtain ⟨_, hb2, _, _, _⟩ := hb
    rw [hwceq, hse] at hb2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb2
    have hb2p : (3 : ℂ) = 1 / 3 * (Audit.A3244.omegaL ^ 2 * (-3 * Audit.A3244.D3L) ^ 1 +
        Audit.A3244.omegaL * (3 * Audit.A3244.D3L) ^ 1) := by
      linear_combination hb2 + (1 / 3 : ℂ) * hsum + (1 / 3 : ℂ) * hfour -
        (1 / 3 : ℂ) * Audit.A3244.omegaL ^ 2 * h1w3 -
        (1 / 3 : ℂ) * Audit.A3244.omegaL ^ 4 * h1w23
    have hR : 1 / 3 * (Audit.A3244.omegaL ^ 2 * (-3 * Audit.A3244.D3L) ^ 1 +
        Audit.A3244.omegaL * (3 * Audit.A3244.D3L) ^ 1) = -3 := by
      linear_combination -Audit.A3244.D3L * hseq + hs2
    have h33 : (3 : ℂ) = -3 := by
      linear_combination hb2p + hR
    have h10 : (1 : ℂ) = 0 := by
      linear_combination (1 / 6 : ℂ) * h33
    have hall : ∀ a b : ℂ, a = b := by
      intro a b
      linear_combination (a - b) * h10
    refine ⟨hall _ _, hall _ _, hall _ _⟩

end Sub.S3244s40
