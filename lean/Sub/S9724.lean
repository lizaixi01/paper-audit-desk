import Mathlib
import Audit.A9074

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9724

open Audit.A9074


-- 反例 (n=1, μ=2, x₀=1)：μ%3=2, x₀≡1(mod 3) 为超吸引不动点，周期=1，
-- 但 valuationMax 给出 v=1，claim_1 第一分支要求周期 = (μ%3)*3^(n-k) = 2，矛盾。

-- valuationMax 2 1 的支撑集合 = {t | t ≤ 1}，故 sSup = 1
lemma vc_2_1_1 : valuationCondition 2 1 2 1 := by
  unfold valuationCondition
  have h : (intLogistic 2)^[2] (1 : ℤ) = 40 := by
    norm_num [intLogistic, Function.iterate_succ_apply']
  rw [h]
  change (40 : ZMod 3) = 1
  decide

lemma vc_2_1_t_le (t : ℕ) (ht : valuationCondition 2 1 2 t) : t ≤ 1 := by
  by_contra hnot
  have ht2 : 2 ≤ t := by omega
  have h40 : (40 : ZMod (3 ^ t)) = 1 := by
    unfold valuationCondition at ht
    have h : (intLogistic 2)^[2] (1 : ℤ) = 40 := by
      norm_num [intLogistic, Function.iterate_succ_apply']
    rw [h] at ht
    simpa using ht
  have hsub : ((40 - 1 : ℤ) : ZMod (3 ^ t)) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (by simpa using h40)
  have hdivz : (3 ^ t : ℤ) ∣ (39 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 39 (3 ^ t)).mp hsub
  have hdiv : (3 ^ t) ∣ 39 := by
    exact Int.ofNat_dvd.mp (by simpa using hdivz)
  have h9 : 9 ∣ 3 ^ t := by
    have : 3 ^ 2 ∣ 3 ^ t := pow_dvd_pow 3 ht2
    norm_num at this ⊢
    exact this
  have h9div39 : 9 ∣ 39 := dvd_trans h9 hdiv
  norm_num at h9div39

lemma vmax_2_1 : valuationMax 2 1 = (1 : ℕ∞) := by
  unfold valuationMax
  apply le_antisymm
  · apply csSup_le
    · exact ⟨(1 : ℕ∞), ⟨1, rfl, vc_2_1_1⟩⟩
    · intro b hb
      rcases hb with ⟨t, rfl, ht⟩
      have ht_le : t ≤ 1 := vc_2_1_t_le t (by simpa [show 2 % 3 = 2 by norm_num] using ht)
      exact_mod_cast ht_le
  · apply le_csSup
    · refine ⟨⊤, ?_⟩; intro a ha; exact le_top
    · exact ⟨1, rfl, vc_2_1_1⟩


-- ringLogistic 2 固定 (1 : ZMod 3)
lemma ring_fix : ringLogistic (n := 1) 2 (1 : ZMod (3 ^ 1)) = 1 := by
  change (2 : ZMod 3) * 1 * (1 + 1) = 1
  decide

lemma orbit_one (k : ℕ) : sequenceOrbit (n := 1) 2 (1 : ZMod (3 ^ 1)) k = 1 := by
  induction k with
  | zero => simp [sequenceOrbit]
  | succ k ih =>
      change (ringLogistic (n := 1) 2)^[k + 1] (1 : ZMod (3 ^ 1)) = 1
      rw [Function.iterate_succ_apply']
      have ih' : ((ringLogistic (n := 1) 2)^[k]) (1 : ZMod (3 ^ 1)) = 1 := by
        simpa [sequenceOrbit] using ih
      rw [ih', ring_fix]

lemma ultPer_one_2 : UltimatelyPeriodic (n := 1) 2 (1 : ZMod (3 ^ 1)) 1 := by
  refine ⟨by norm_num, 0, ?_⟩
  intro k
  rw [orbit_one, orbit_one]

lemma period_pos_2 : 0 < sequencePeriod (n := 1) 2 (1 : ZMod (3 ^ 1)) := by
  classical
  unfold sequencePeriod
  by_cases hex : ∃ L : ℕ, UltimatelyPeriodic (n := 1) 2 (1 : ZMod (3 ^ 1)) L
  · rw [dif_pos hex]; exact (Nat.find_spec hex).1
  · exact False.elim (hex ⟨1, ultPer_one_2⟩)

lemma period_le_one_2 : sequencePeriod (n := 1) 2 (1 : ZMod (3 ^ 1)) ≤ 1 := by
  classical
  unfold sequencePeriod
  by_cases hex : ∃ L : ℕ, UltimatelyPeriodic (n := 1) 2 (1 : ZMod (3 ^ 1)) L
  · rw [dif_pos hex]
    exact Nat.find_min' hex ultPer_one_2
  · simp [hex]

lemma period_one_2 : sequencePeriod (n := 1) 2 (1 : ZMod (3 ^ 1)) = 1 := by
  have hp := period_pos_2
  have hle := period_le_one_2
  omega

theorem solution : ¬ Audit.A9074.claim_1 := by
  intro h
  have hc := h 1 (by norm_num) 2 (1 : ZMod (3 ^ 1))
  dsimp only at hc
  norm_num only [pow_one] at hc
  have hti : transientIndex (n := 1) (1 : ZMod (3 ^ 1)) = 2 := by
    unfold transientIndex; decide
  have hoi : orbitInt (n := 1) 2 (1 : ZMod (3 ^ 1)) 2 = 1 := by
    unfold orbitInt
    have ho : ((ringLogistic (n := 1) 2)^[2]) (1 : ZMod (3 ^ 1)) = 1 := by
      simp [Function.iterate_succ_apply', ring_fix]
    rw [ho]
    decide
  rw [hti, hoi] at hc
  have hv : valuationMax 2 1 = (1 : ℕ∞) := vmax_2_1
  rcases hc with ⟨h1, h2⟩
  have hvk : valuationMax 2 1 = (1 : ℕ∞) := hv
  have heq := h1 1 (by simpa using hvk) (by norm_num)
  rw [period_one_2] at heq
  norm_num at heq

end Sub.S9724
