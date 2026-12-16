import Mathlib
import Audit.A3489
import Audit.A3489s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s2

theorem solution : Audit.A3489.claim_2 ↔ Audit.A3489s2.claim_1 := by
  constructor
  · intro h N s hs htB
    by_cases hN2 : 2 ≤ N
    · set sFin : Fin N → Bool := fun j => decide (s (j.val + 1) = 1) with hsFin_def
      have hspin : ∀ j : Fin N, Audit.A3489.spinVal (sFin j) = s (j.val + 1) := by
        intro j
        have hj : j.val < N := j.isLt
        rcases hs j.val hj with h1 | h1
        · simp [hsFin_def, Audit.A3489.spinVal, h1]
        · have hne : ¬ s (j.val + 1) = 1 := by
            rw [h1]
            norm_num
          simp [hsFin_def, Audit.A3489.spinVal, hne, h1]
      have hcorr : ∀ k : ℕ, Audit.A3489.corr sFin k = Audit.A3489s2.Ck N s k := by
        intro k
        unfold Audit.A3489.corr Audit.A3489s2.Ck
        trans (∑ i : Fin (N - k), s (i.val + 1) * s (i.val + 1 + k))
        · apply Finset.sum_congr rfl
          intro i _
          have hi := i.isLt
          have hi1 : i.val < N := by omega
          have hi2 : i.val + k < N := by omega
          rw [hspin ⟨i.val, hi1⟩, hspin ⟨i.val + k, hi2⟩]
          rw [show i.val + k + 1 = i.val + 1 + k by ring]
        · exact Fin.sum_univ_eq_sum_range (fun i => s (i + 1) * s (i + 1 + k)) (N - k)
      have hBfin : Audit.A3489.IsBarker sFin := by
        intro k hk1 hk2
        rw [hcorr k]
        exact htB k hk1 hk2
      have hreal := h N sFin hN2 hBfin
      have henergy : Audit.A3489.energy sFin = Audit.A3489s2.energy N s := by
        unfold Audit.A3489.energy Audit.A3489s2.energy
        apply Finset.sum_congr rfl
        intro k _
        rw [hcorr k]
      have hcast_merit : ((Audit.A3489s2.merit N s : ℚ) : ℝ) = Audit.A3489.meritFactor sFin := by
        unfold Audit.A3489.meritFactor Audit.A3489s2.merit
        rw [henergy]
        push_cast
        ring
      have hrhs : (((if Even N then (N : ℚ) else (N : ℚ) ^ 2 / ((N : ℚ) - 1)) : ℚ) : ℝ) =
          if Even N then (N : ℝ) else (N : ℝ) ^ 2 / ((N : ℝ) - 1) := by
        by_cases hE : Even N <;> simp [hE]
      have hcast_eq : ((Audit.A3489s2.merit N s : ℚ) : ℝ) =
          (((if Even N then (N : ℚ) else (N : ℚ) ^ 2 / ((N : ℚ) - 1)) : ℚ) : ℝ) := by
        rw [hcast_merit, hreal, hrhs]
      exact_mod_cast hcast_eq
    · have hNlt : N < 2 := by omega
      have henergy0 : Audit.A3489s2.energy N s = 0 := by
        unfold Audit.A3489s2.energy
        rw [Finset.Ico_eq_empty_of_le (show N ≤ 1 by omega)]
        simp
      have hmerit0 : Audit.A3489s2.merit N s = 0 := by
        unfold Audit.A3489s2.merit
        rw [henergy0]
        simp
      have hrhs0 : (if Even N then (N : ℚ) else (N : ℚ) ^ 2 / ((N : ℚ) - 1)) = 0 := by
        have hN01 : N = 0 ∨ N = 1 := by omega
        rcases hN01 with rfl | rfl <;> norm_num
      rw [hmerit0, hrhs0]
  · intro h N s hN2 hB
    set t : ℕ → ℤ := fun n => if hn : n - 1 < N then Audit.A3489.spinVal (s ⟨n - 1, hn⟩) else 1 with ht_def
    have ht_eq : ∀ i : ℕ, ∀ hi : i < N, t (i + 1) = Audit.A3489.spinVal (s ⟨i, hi⟩) := by
      intro i hi
      simp [ht_def, hi]
    have htvals : ∀ i : ℕ, i < N → t (i + 1) = 1 ∨ t (i + 1) = -1 := by
      intro i hi
      rw [ht_eq i hi]
      cases hb : s ⟨i, hi⟩ <;> simp [Audit.A3489.spinVal, hb]
    have hcorr : ∀ k : ℕ, Audit.A3489.corr s k = Audit.A3489s2.Ck N t k := by
      intro k
      unfold Audit.A3489.corr Audit.A3489s2.Ck
      trans (∑ i : Fin (N - k), t (i.val + 1) * t (i.val + 1 + k))
      · apply Finset.sum_congr rfl
        intro i _
        have hi := i.isLt
        have hi1 : i.val < N := by omega
        have hi2 : i.val + k < N := by omega
        rw [← ht_eq i.val hi1, ← ht_eq (i.val + k) hi2]
        rw [show i.val + k + 1 = i.val + 1 + k by ring]
      · exact Fin.sum_univ_eq_sum_range (fun i => t (i + 1) * t (i + 1 + k)) (N - k)
    have htB : Audit.A3489s2.isBarker N t := by
      intro k hk1 hk2
      rw [← hcorr k]
      exact hB k hk1 hk2
    have hq := h N t htvals htB
    have henergy : Audit.A3489.energy s = Audit.A3489s2.energy N t := by
      unfold Audit.A3489.energy Audit.A3489s2.energy
      apply Finset.sum_congr rfl
      intro k _
      rw [hcorr k]
    have hcast_merit : ((Audit.A3489s2.merit N t : ℚ) : ℝ) = Audit.A3489.meritFactor s := by
      unfold Audit.A3489.meritFactor Audit.A3489s2.merit
      rw [henergy]
      push_cast
      ring
    have hrhs : (((if Even N then (N : ℚ) else (N : ℚ) ^ 2 / ((N : ℚ) - 1)) : ℚ) : ℝ) =
        if Even N then (N : ℝ) else (N : ℝ) ^ 2 / ((N : ℝ) - 1) := by
      by_cases hE : Even N <;> simp [hE]
    have hcast_eq : ((Audit.A3489s2.merit N t : ℚ) : ℝ) =
        (((if Even N then (N : ℚ) else (N : ℚ) ^ 2 / ((N : ℚ) - 1)) : ℚ) : ℝ) := by
      rw [hq]
    rw [← hcast_merit, hcast_eq, hrhs]

end Sub.S3489s2
