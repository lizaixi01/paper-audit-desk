import Mathlib
import Audit.A3038
import Audit.A3038s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3038s7

private lemma primeRecipSum_eq_F_sum (D : ℝ) :
    Audit.A3038.primeRecipSum D = Audit.A3038s7.F_sum D :=
  rfl

private lemma mertensConst_eq_mertensB1 :
    Audit.A3038.mertensConst = Audit.A3038s7.mertensB1 := by
  unfold Audit.A3038.mertensConst Audit.A3038s7.mertensB1 Audit.A3038s7.F_sum
  congr 1
  ext m
  simp

private lemma srND_eq_sr (r : ℕ) (N D : ℝ) :
    Audit.A3038.SrND r N D = Audit.A3038s7.Sr N D r := by
  unfold Audit.A3038.SrND Audit.A3038s7.Sr
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hm1, hmN, hsq, hcard, hpf⟩
    refine ⟨?_, hm1, hmN, hsq, hcard, hpf⟩
    exact lt_of_not_ge fun hle =>
      not_le_of_gt hmN (le_trans (Nat.le_ceil N) (Nat.cast_le.mpr hle))
  · rintro ⟨hm_range, hm0, hmN, hsq, hcard, hpf⟩
    exact ⟨Nat.lt_succ_of_lt hm_range, hm0, hmN, hsq, hcard, hpf⟩

private lemma srkND_eq_srk (r k : ℕ) (N D : ℝ) :
    Audit.A3038.SrkND r k N D = Audit.A3038s7.Srk N D r k := by
  unfold Audit.A3038.SrkND Audit.A3038s7.Srk Audit.A3038s7.N1
  dsimp only
  rw [srND_eq_sr, primeRecipSum_eq_F_sum, mertensConst_eq_mertensB1]
  ext m
  simp only [Finset.mem_filter] <;> rfl

private lemma bad_eq_sr_bad (N D : ℝ) (r : ℕ) :
    (Finset.range (r + 1)).biUnion (fun k =>
      if (r : ℝ) ^ ((2 : ℝ) / 3) < |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)| then
        Audit.A3038.SrkND r k N D
      else ∅) = Audit.A3038s7.Sr_bad N D r := by
  unfold Audit.A3038s7.Sr_bad
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, srkND_eq_srk]
  constructor
  · rintro ⟨k, hk, hmem⟩
    by_cases hcond : (r : ℝ) ^ ((2 : ℝ) / 3) < |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)|
    · rw [if_pos hcond] at hmem
      exact ⟨k, ⟨hk, hcond⟩, hmem⟩
    · rw [if_neg hcond] at hmem
      simp at hmem
  · rintro ⟨k, ⟨hk, hcond⟩, hmem⟩
    refine ⟨k, hk, ?_⟩
    have hcond' : (r : ℝ) ^ ((2 : ℝ) / 3) < |(r : ℝ) - (0.5 : ℝ) * (k : ℝ)| := hcond
    rw [if_pos hcond']
    exact hmem

private lemma sr_bad_subset_sr (N D : ℝ) (r : ℕ) :
    Audit.A3038s7.Sr_bad N D r ⊆ Audit.A3038s7.Sr N D r := by
  intro m hm
  unfold Audit.A3038s7.Sr_bad Audit.A3038s7.Srk at hm
  simp only [Finset.mem_biUnion, Finset.mem_filter] at hm
  rcases hm with ⟨k, _, hm_sr, _⟩
  exact hm_sr

private lemma ratio_le_one (N D : ℝ) (r : ℕ) :
    ((Audit.A3038s7.Sr_bad N D r).card : ℝ) / ((Audit.A3038s7.Sr N D r).card : ℝ) ≤ 1 := by
  by_cases h0 : (Audit.A3038s7.Sr N D r).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((Audit.A3038s7.Sr N D r).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos, one_mul]
    exact Nat.cast_le.mpr (Finset.card_le_card (sr_bad_subset_sr N D r))

private lemma sr_card_eq_zero_of_lt_one {N D : ℝ} (r : ℕ) (hN : N < 1) :
    (Audit.A3038s7.Sr N D r).card = 0 := by
  suffices h : Audit.A3038s7.Sr N D r = ∅ by simp [h]
  ext n
  simp only [Audit.A3038s7.Sr, Finset.mem_filter]
  constructor
  · rintro ⟨_, hn0, hnN, _⟩
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    linarith
  · intro hn
    simp at hn

private lemma exp_neg_rpow_le {c N N₀ : ℝ}
    (hc : 0 < c) (h1N : 1 ≤ N) (hNN₀ : N < N₀) (hloglog : 0 < Real.log (Real.log N)) :
    Real.exp (-c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) ≤
      Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) := by
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg h1N
  have hlogN_pos : 0 < Real.log N := by
    rcases eq_or_lt_of_le hlogN_nonneg with h0 | hpos
    · rw [← h0, Real.log_zero] at hloglog
      linarith
    · exact hpos
  have hN_pos : 0 < N := by linarith
  have hlogN_le_logN₀ : Real.log N ≤ Real.log N₀ := Real.log_le_log hN_pos (le_of_lt hNN₀)
  have hloglog_le : Real.log (Real.log N) ≤ Real.log (Real.log N₀) :=
    Real.log_le_log hlogN_pos hlogN_le_logN₀
  have hrpow_le : (Real.log (Real.log N)) ^ ((1 : ℝ) / 3) ≤
      (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (le_of_lt hloglog) hloglog_le (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hc)

theorem solution : Audit.A3038.claim_7 ↔ Audit.A3038s7.claim_1 := by
  constructor
  · intro h7 ε hε0 hε1
    rcases h7 ε hε0 hε1 with ⟨c, C, N₀, hc, hC, hbound⟩
    refine ⟨c, max C (Real.exp (c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3))), hc,
      lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    intro N D r hD hND hr
    dsimp only
    intro h1er hu1 hu2
    by_cases hN₀ : N₀ ≤ N
    · have h7b := hbound N D r hN₀ hD hND hr
        h1er
        (by rw [primeRecipSum_eq_F_sum, mertensConst_eq_mertensB1]; exact hu1)
        (by rw [primeRecipSum_eq_F_sum, mertensConst_eq_mertensB1]; exact hu2)
      dsimp only at h7b
      rw [bad_eq_sr_bad, srND_eq_sr] at h7b
      exact le_trans h7b (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · have hN_lt : N < N₀ := not_le.mp hN₀
      by_cases h1N : 1 ≤ N
      · have hloglog : 0 < Real.log (Real.log N) :=
          lt_trans (mul_pos (by linarith) hD) hND
        have h1 : Real.exp (c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) *
            Real.exp (-c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        have hexp_le :
            Real.exp (-c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) ≤
              Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) :=
          exp_neg_rpow_le hc h1N hN_lt hloglog
        have hC' : 0 ≤ max C (Real.exp (c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3))) :=
          le_trans (le_of_lt hC) (le_max_left _ _)
        calc
          ((Audit.A3038s7.Sr_bad N D r).card : ℝ) / ((Audit.A3038s7.Sr N D r).card : ℝ)
            ≤ 1 := ratio_le_one N D r
          _ = Real.exp (c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) *
                Real.exp (-c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) := h1.symm
          _ ≤ max C (Real.exp (c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3))) *
                Real.exp (-c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
          _ ≤ max C (Real.exp (c * (Real.log (Real.log N₀)) ^ ((1 : ℝ) / 3))) *
                Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hexp_le hC'
      · have hsr0 : (Audit.A3038s7.Sr N D r).card = 0 :=
          sr_card_eq_zero_of_lt_one r (not_le.mp h1N)
        rw [hsr0, Nat.cast_zero, div_zero]
        exact mul_nonneg (le_trans (le_of_lt hC) (le_max_left _ _)) (Real.exp_nonneg _)
  · intro h1 ε hε0 hε1
    rcases h1 ε hε0 hε1 with ⟨c, C, hc, hC, hbound⟩
    refine ⟨c, C, 0, hc, hC, ?_⟩
    intro N D r _ hD hND hr
    dsimp only
    intro h1er hu1 hu2
    rw [primeRecipSum_eq_F_sum, mertensConst_eq_mertensB1] at hu1 hu2
    have h1b := hbound N D r hD hND hr h1er hu1 hu2
    rw [bad_eq_sr_bad, srND_eq_sr]
    exact h1b

end Sub.S3038s7
