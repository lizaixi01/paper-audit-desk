import Mathlib
import Audit.A7552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9247

open Set Filter Topology MeasureTheory
open Audit.A7552

theorem prove_claim_1 : Audit.A7552.claim_1 := by
  intro n hn φ hauto hpreset
  obtain ⟨f, hsolves, _⟩ := hauto
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : State n)
  have htraj := (hsolves x).1
  have h0 : φ x 0 = x := htraj.1
  have hac : AbsolutelyContinuousOnInterval (φ x) 0 1 := htraj.2.1 1 one_pos
  have hcont : ContinuousOn (φ x) (Icc 0 1) := by
    have h := hac.uniformContinuousOn.continuousOn
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  have hwithin : ContinuousWithinAt (φ x) (Icc 0 1) 0 :=
    hcont 0 ⟨le_rfl, by norm_num⟩
  rw [Metric.continuousWithinAt_iff] at hwithin
  obtain ⟨δ, hδ, hδ'⟩ := hwithin (‖x‖ / 2) (by positivity)
  set t : ℝ := min (δ / 2) (1 / 2) with ht
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  have htIcc : t ∈ Icc (0 : ℝ) 1 :=
    ⟨htpos.le, le_trans (min_le_right _ _) (by norm_num)⟩
  have hdist : dist t 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos htpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hclose := hδ' htIcc hdist
  obtain ⟨ρ, _, hsettled⟩ := hpreset t htpos
  have hzero : φ x t = 0 := hsettled x t le_rfl
  rw [hzero, h0, dist_zero_left] at hclose
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  linarith

end Sub.S9247
