import Mathlib
import Audit.A3069
import Audit.A3069s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3069s8

open Classical

private lemma ediam_ne_top_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : Set X) : Metric.ediam E ≠ ⊤ := by
  obtain ⟨C, hC⟩ :=
    Metric.isBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set X)).isBounded
  have hed : Metric.ediam E ≤ ENNReal.ofReal C := by
    refine Metric.ediam_le fun x _ y _ => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hC (Set.mem_univ x) (Set.mem_univ y))
  exact ne_of_lt (lt_of_le_of_lt hed ENNReal.ofReal_lt_top)

private lemma ediam_eq_ofReal_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : Set X) : Metric.ediam E = ENNReal.ofReal (Metric.diam E) :=
  (ENNReal.ofReal_toReal (ediam_ne_top_of_compact E)).symm

private lemma ediam_lt_ofReal_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : Set X) (δ : ℝ) :
    Metric.ediam E < ENNReal.ofReal δ ↔ Metric.diam E < δ := by
  rw [ediam_eq_ofReal_diam E, ← not_le, ← not_le, not_iff_not]
  exact ENNReal.ofReal_le_ofReal_iff Metric.diam_nonneg

private lemma diamPow_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : Set X) {s : ℝ} (hs : 0 ≤ s) :
    Audit.A3069.diamPow s E =
      if E.Nonempty then ENNReal.ofReal (Metric.diam E ^ s) else 0 := by
  unfold Audit.A3069.diamPow
  by_cases hE : E.Nonempty
  · rw [if_neg hE.ne_empty, if_pos hE, ediam_eq_ofReal_diam E,
      ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs]
  · rw [if_pos (Set.not_nonempty_iff_eq_empty.mp hE), if_neg hE]

private lemma rpow_six_eq (s : ℝ) :
    (6 : ENNReal) ^ s = ENNReal.ofReal ((6 : ℝ) ^ s) := by
  have h6 : ENNReal.ofReal (6 : ℝ) = (6 : ENNReal) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    norm_num
  rw [← h6, ENNReal.ofReal_rpow_of_pos (by norm_num)]

private lemma hausdorffContent_eq (X : Type) [MetricSpace X] [CompactSpace X]
    (δ s : ℝ) (hs : 0 ≤ s) :
    Audit.A3069.hausdorffContent X δ s = Audit.A3069s8.hausdorffContent X δ s := by
  unfold Audit.A3069.hausdorffContent Audit.A3069s8.hausdorffContent
  apply le_antisymm
  · apply le_sInf
    rintro val ⟨E, hcov, hdiam, rfl⟩
    refine le_trans (iInf_le _ E) ?_
    refine le_trans (iInf_le _ hcov) ?_
    refine le_trans (iInf_le _ fun n => (ediam_lt_ofReal_iff (E n) δ).mpr (hdiam n)) ?_
    refine le_of_eq (tsum_congr fun n => ?_)
    exact diamPow_eq (E n) hs
  · refine le_iInf fun E => le_iInf fun hcov => le_iInf fun hdiam => ?_
    apply sInf_le
    refine ⟨E, hcov, fun n => (ediam_lt_ofReal_iff (E n) δ).mp (hdiam n), ?_⟩
    refine tsum_congr fun n => ?_
    exact diamPow_eq (E n) hs

private lemma weightedHausdorffContent_eq (X : Type) [MetricSpace X] [CompactSpace X]
    (δ s : ℝ) (hs : 0 ≤ s) :
    Audit.A3069.weightedHausdorffContent X δ s =
      Audit.A3069s8.weightedHausdorffContent X δ s := by
  unfold Audit.A3069.weightedHausdorffContent Audit.A3069s8.weightedHausdorffContent
  apply le_antisymm
  · apply le_sInf
    rintro val ⟨E, c, hc, hdiam, hcov, rfl⟩
    refine le_trans (iInf_le _ E) ?_
    refine le_trans (iInf_le _ c) ?_
    refine le_trans (iInf_le _ hc) ?_
    refine le_trans (iInf_le _ fun n => (ediam_lt_ofReal_iff (E n) δ).mpr (hdiam n)) ?_
    refine le_trans (iInf_le _ hcov) ?_
    refine le_of_eq (tsum_congr fun n => ?_)
    rw [diamPow_eq (E n) hs]
    by_cases hE : (E n).Nonempty
    · rw [if_pos hE, if_pos hE, ← ENNReal.ofReal_mul (hc n).le]
    · rw [if_neg hE, if_neg hE, mul_zero]
  · refine le_iInf fun E => le_iInf fun c => le_iInf fun hc =>
      le_iInf fun hdiam => le_iInf fun hcov => ?_
    apply sInf_le
    refine ⟨E, c, hc, fun n => (ediam_lt_ofReal_iff (E n) δ).mp (hdiam n), hcov, ?_⟩
    refine tsum_congr fun n => ?_
    rw [diamPow_eq (E n) hs]
    by_cases hE : (E n).Nonempty
    · rw [if_pos hE, if_pos hE, ← ENNReal.ofReal_mul (hc n).le]
    · rw [if_neg hE, if_neg hE, mul_zero]

theorem solution : Audit.A3069.claim_8 ↔ Audit.A3069s8.claim_1 := by
  constructor
  · intro h X instM instC δ s hδ hs
    have h' := @h X instM instC δ s hδ hs
    rw [hausdorffContent_eq X (6 * δ) s hs,
      weightedHausdorffContent_eq X δ s hs,
      rpow_six_eq] at h'
    exact h'
  · intro h X instM instC δ s hδ hs
    have h' := h X δ s hδ hs
    rw [← hausdorffContent_eq X (6 * δ) s hs,
      ← weightedHausdorffContent_eq X δ s hs,
      ← rpow_six_eq] at h'
    exact h'

end Sub.S3069s8
