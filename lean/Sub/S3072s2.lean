import Mathlib
import Audit.A3072
import Audit.A3072s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3072s2

theorem solution : Audit.A3072.claim_2 ↔ Audit.A3072s2.claim_1 := by
  have hLCM : Audit.A3072.commonLCM 1 = 1 := by
    unfold Audit.A3072.commonLCM
    norm_num [Finset.range_one, Finset.lcm_singleton]
  have hEq : ∀ a b k : ℤ,
      Audit.A3072.paperEquation 1 a b k ↔ a - 2 * b = -k * b := by
    intro a b k
    unfold Audit.A3072.paperEquation
    rw [hLCM]
    constructor
    · intro h
      have h' : (1 : ℤ) * a - 2 * 1 * b = -k * b := h
      linarith
    · intro h
      have h' : (1 : ℤ) * a - 2 * 1 * b = a - 2 * b := by ring
      rw [h']
      exact h
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b k hk
      obtain ⟨hk0, hk1, hdvd, heq⟩ := hk
      rcases lt_or_ge 0 b with hb | hb
      · have hex : ∃ kk : ℤ, 0 ≤ kk ∧ kk ≤ 1 ∧ (1 : ℤ) ∣ kk * b ∧
            Audit.A3072.paperEquation 1 a b kk :=
          ⟨k, hk0, hk1, hdvd, (hEq a b k).mpr heq⟩
        rcases (h a b hb).mp hex with h2 | h2
        · exact ⟨Or.inl (by linarith), Or.inl h2⟩
        · exact ⟨Or.inr (by linarith), Or.inr h2⟩
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · have h0 : a - 2 * b = 0 := by
            have h' : a - 2 * b = -(0 : ℤ) * b := heq
            linarith
          exact ⟨Or.inl h0, Or.inl (by linarith)⟩
        · have h1 : a - 2 * b = -b := by
            have h' : a - 2 * b = -(1 : ℤ) * b := heq
            linarith
          exact ⟨Or.inr h1, Or.inr (by linarith)⟩
    · have hex := (h 2 1 (by norm_num)).mpr (Or.inl (by norm_num))
      obtain ⟨k, hk0, hk1, hdvd, hp⟩ := hex
      have heq : (2 : ℤ) - 2 * 1 = -k * 1 := (hEq 2 1 k).mp hp
      refine ⟨2, 1, k, hk0, hk1, hdvd, heq, ?_⟩
      linarith
    · have hex := (h 1 1 (by norm_num)).mpr (Or.inr (by norm_num))
      obtain ⟨k, hk0, hk1, hdvd, hp⟩ := hex
      have heq : (1 : ℤ) - 2 * 1 = -k * 1 := (hEq 1 1 k).mp hp
      refine ⟨1, 1, k, hk0, hk1, hdvd, heq, ?_⟩
      linarith
  · intro h a b hb
    obtain ⟨h1, h2, h3⟩ := h
    constructor
    · intro hex
      obtain ⟨k, hk0, hk1, hdvd, hp⟩ := hex
      have heq : a - 2 * b = -k * b := (hEq a b k).mp hp
      exact (h1 a b k ⟨hk0, hk1, hdvd, heq⟩).2
    · intro hor
      rcases hor with h2 | h2
      · refine ⟨0, le_refl 0, by norm_num, one_dvd _, ?_⟩
        apply (hEq a b 0).mpr
        have hz' : a - 2 * b = 0 := by linarith
        have hgoal : a - 2 * b = -(0 : ℤ) * b := by linarith
        exact hgoal
      · refine ⟨1, by norm_num, le_refl 1, one_dvd _, ?_⟩
        apply (hEq a b 1).mpr
        have hz' : a - 2 * b = -b := by linarith
        have hgoal : a - 2 * b = -(1 : ℤ) * b := by linarith
        exact hgoal

end Sub.S3072s2
