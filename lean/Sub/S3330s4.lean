import Mathlib
import Audit.A3330
import Audit.A3330s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3330s4

theorem solution : Audit.A3330.claim_4 ↔ Audit.A3330s4.claim_1 := by
  have hsum : ∀ (n : ℕ) (p ε : ℝ),
      (∑ j ∈ (Finset.range (n + 1)).filter
        (fun j : ℕ => ε * ((n : ℝ) * p) ≤ |(j : ℝ) - (n : ℝ) * p|),
        Audit.A3330.binomProb n p j) =
      Audit.A3330s4.binomialProbability n p
        (fun k => |(k : ℝ) - Audit.A3330s4.binomialMean n p| ≥
          ε * Audit.A3330s4.binomialMean n p) := by
    intro n p ε
    simp [Audit.A3330.binomProb, Audit.A3330s4.binomialMass,
      Audit.A3330s4.binomialProbability, Audit.A3330s4.binomialMean,
      Finset.sum_filter]
  constructor
  · intro h n p ε hp0 hp1 hε
    by_cases hmid : 0 < p ∧ p < 1
    · rw [← hsum n p ε]
      exact h n p ε hmid.1 hmid.2 hε
    · have hp01 : p = 0 ∨ p = 1 := by
        rcases eq_or_lt_of_le hp0 with h0 | h0
        · exact Or.inl h0.symm
        · have hnot : ¬ p < 1 := fun hp1' => hmid ⟨h0, hp1'⟩
          exact Or.inr (le_antisymm hp1 (not_lt.mp hnot))
      rcases hp01 with rfl | rfl
      · rw [← hsum n 0 ε]
        have hsum0 :
            (∑ j ∈ (Finset.range (n + 1)).filter
              (fun j : ℕ => ε * ((n : ℝ) * (0 : ℝ)) ≤
                |(j : ℝ) - (n : ℝ) * (0 : ℝ)|),
              Audit.A3330.binomProb n 0 j) = 1 := by
          rw [Finset.sum_filter]
          rw [Finset.sum_eq_single_of_mem (0 : ℕ) (by simp)]
          · simp [Audit.A3330.binomProb]
          · intro b _ hb0
            have hmass : Audit.A3330.binomProb n 0 b = 0 := by
              simp [Audit.A3330.binomProb, hb0]
            by_cases hc : ε * ((n : ℝ) * (0 : ℝ)) ≤
                |(b : ℝ) - (n : ℝ) * (0 : ℝ)|
            · rw [if_pos hc]
              exact hmass
            · rw [if_neg hc]
        rw [hsum0]
        simp only [Audit.A3330s4.binomialMean, mul_zero, zero_mul, neg_zero,
          zero_div, Real.exp_zero, mul_one]
        norm_num
      · by_cases hn : n = 0
        · subst hn
          rw [← hsum 0 1 ε]
          simp [Audit.A3330.binomProb, Audit.A3330s4.binomialMean]
        · rw [← hsum n 1 ε]
          have hsum0 :
              (∑ j ∈ (Finset.range (n + 1)).filter
                (fun j : ℕ => ε * ((n : ℝ) * (1 : ℝ)) ≤
                  |(j : ℝ) - (n : ℝ) * (1 : ℝ)|),
                Audit.A3330.binomProb n 1 j) = 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_eq_zero
            intro k hk
            have hklt : k < n + 1 := Finset.mem_range.mp hk
            by_cases hkn : k = n
            · have hpos : (0 : ℝ) < ε * (n : ℝ) :=
                mul_pos hε (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
              have hnc : ¬ ε * ((n : ℝ) * (1 : ℝ)) ≤
                  |(k : ℝ) - (n : ℝ) * (1 : ℝ)| := by
                rw [hkn]
                simp only [mul_one, sub_self, abs_zero]
                exact not_le.mpr hpos
              rw [if_neg hnc]
            · have hmass : Audit.A3330.binomProb n 1 k = 0 := by
                have hnk : n - k ≠ 0 := by omega
                simp [Audit.A3330.binomProb, hnk]
              by_cases hc : ε * ((n : ℝ) * (1 : ℝ)) ≤
                  |(k : ℝ) - (n : ℝ) * (1 : ℝ)|
              · rw [if_pos hc]
                exact hmass
              · rw [if_neg hc]
          rw [hsum0]
          exact mul_nonneg (by norm_num) (Real.exp_nonneg _)
  · intro h n p ε hp0 hp1 hε
    have hle := h n p ε hp0.le hp1.le hε
    rw [← hsum n p ε] at hle
    exact hle

end Sub.S3330s4
