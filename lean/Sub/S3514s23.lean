import Mathlib
import Audit.A3514
import Audit.A3514s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s23

open Audit.A3514 Audit.A3514s23 Finset

private theorem tail_def (m : ℕ) (a K : ℝ) :
    binProb m a K = binomTail m a (K * (m : ℝ) * a) := rfl

private theorem domain (K : ℝ) :
    1 < K ↔ ∃ d : ℝ, 0 < d ∧ 1 + epsOfDelta d < K := by
  unfold epsOfDelta gammaOfDelta
  constructor
  · intro h
    exact ⟨75*(K-1),by linarith,by linarith⟩
  · rintro ⟨d,hd,h⟩
    linarith

private theorem completeTail (m : ℕ) (a t : ℝ) :
    binomTail m a t + (∑ j ∈ range (m+1), if (j : ℝ) < t then binomMass m j a else 0) = 1 := by
  unfold binomTail
  rw [← sum_add_distrib]
  calc
    _ = ∑ j ∈ range (m+1), a^j * (1-a)^(m-j) * (m.choose j : ℝ) := by
      refine sum_congr rfl fun j _ => ?_
      rcases le_or_gt t (j : ℝ) with hj|hj
      · rw [if_pos hj,if_neg (not_lt.mpr hj),add_zero,binomMass]
        ring
      · rw [if_neg (not_le.mpr hj),if_pos hj,zero_add,binomMass]
        ring
    _ = 1 := by rw [← add_pow,add_sub_cancel,one_pow]

theorem solution : Audit.A3514.claim_23 ↔ Audit.A3514s23.claim_1 := by
  constructor
  · intro h d K m a _ _ ha hb
    exact (tail_def m a K) ▸ h m a K ha hb
  · intro h m a K ha hb
    rw [tail_def]
    rcases lt_or_ge 1 K with hK | hK
    · obtain ⟨d,hd,he⟩ := (domain K).mp hK
      exact h d K m a hd he ha hb
    · rw [← completeTail m a (K * (m : ℝ) * a)]
      apply le_add_of_nonneg_right
      apply sum_nonneg
      intro j _
      split
      · unfold binomMass
        have hp := sub_nonneg.mpr hb
        positivity
      · exact le_rfl

end Sub.S3514s23
