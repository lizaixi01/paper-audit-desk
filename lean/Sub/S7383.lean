import Mathlib
import Audit.A3766

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7383

open Audit.A3766
open scoped BigOperators

lemma dpUParitySampleProbability_pointMass {d n : ℕ} (x₀ : DpUBits d)
    (z : Fin n → DpUBits d) :
    dpUParitySampleProbability (fun y => if y = x₀ then (1 : ℝ) else 0) z =
      if z = (fun _ => x₀) then 1 else 0 := by
  classical
  unfold dpUParitySampleProbability
  by_cases h : z = fun _ => x₀
  · rw [h]
    simp
  · rw [if_neg h]
    have hex : ∃ i, z i ≠ x₀ := by
      by_contra hcon
      push_neg at hcon
      exact h (funext hcon)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma dpUParityRisk_pointMass {d : ℕ} (x₀ h r : DpUBits d) :
    dpUParityRisk (fun y => if y = x₀ then (1 : ℝ) else 0) h r =
      if dpUParity h x₀ = dpUParity r x₀ then 0 else 1 := by
  classical
  unfold dpUParityRisk
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x₀) hx

lemma dpUParityRisk_pointMass_le {d : ℕ} (x₀ h r : DpUBits d) {α : ℝ}
    (hα : 0 < α) (hα' : α < 1/2) :
    dpUParityRisk (fun y => if y = x₀ then (1 : ℝ) else 0) h r ≤ α ↔
      dpUParity h x₀ = dpUParity r x₀ := by
  rw [dpUParityRisk_pointMass]
  by_cases heq : dpUParity h x₀ = dpUParity r x₀
  · rw [if_pos heq]
    exact iff_of_true (by linarith) heq
  · rw [if_neg heq]
    exact iff_of_false (by intro hle; linarith) heq

theorem dpUParityPACRate_to_uniformPointRate (cost : ℕ → ℝ → ℝ → ℝ) :
    dpUParityPACRate cost true → dpUUniformPointRate cost := by
  intro hh
  obtain ⟨d₀, C, hC, m, A, hlaw, hyp⟩ := hh
  refine ⟨d₀, C, hC, m, A, hlaw, ?_⟩
  intro d hd hdpos ε α β hε hα hα' hβ hβ'
  obtain ⟨hm, _, hpac⟩ := hyp d hd hdpos ε α β hε hα hα' hβ hβ'
  refine ⟨by simpa using hm, ?_⟩
  intro x r
  have hpos : ∀ y : DpUBits d, 0 ≤ (fun y => if y = x then (1 : ℝ) else 0) y := by
    intro y
    dsimp only
    split_ifs <;> norm_num
  have hsum : ∑ y : DpUBits d, (fun y => if y = x then (1 : ℝ) else 0) y = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hpac' := hpac r (fun y => if y = x then (1 : ℝ) else 0) hpos hsum
  have hcollapse :
      (∑ z : Fin (m d ε α β) → DpUBits d,
        dpUParitySampleProbability (fun y => if y = x then (1 : ℝ) else 0) z *
          (∑ h : DpUBits d,
            if dpUParityRisk (fun y => if y = x then (1 : ℝ) else 0) h r ≤ α then
              A d ε α β (fun j => (z j, dpUParity r (z j))) h
            else 0)) =
      ∑ h : DpUBits d,
        if dpUParity h x = dpUParity r x then
          A d ε α β (fun _ => (x, dpUParity r x)) h
        else 0 := by
    rw [Finset.sum_eq_single (fun _ => x)]
    · rw [dpUParitySampleProbability_pointMass]
      rw [if_pos rfl, one_mul]
      apply Finset.sum_congr rfl
      intro h _
      by_cases heq : dpUParity h x = dpUParity r x
      · rw [if_pos ((dpUParityRisk_pointMass_le x h r hα hα').mpr heq), if_pos heq]
      · rw [if_neg (fun hle => heq ((dpUParityRisk_pointMass_le x h r hα hα').mp hle)),
          if_neg heq]
    · intro z _ hz
      rw [dpUParitySampleProbability_pointMass, if_neg hz, zero_mul]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  rw [hcollapse] at hpac'
  unfold dpUBinaryOutputMass
  exact hpac'

theorem dpURefutePublishedParityRemark : ¬ dpUPublishedParityRemark := by
  intro hh
  exact dpURefuteNoCeilFinalParityRate
    (dpUParityPACRate_to_uniformPointRate dpUFinalParityRemarkCost hh.2)

theorem refute_claim_34 : ¬ Audit.A3766.claim_34 := dpURefutePublishedParityRemark

end Sub.S7383
