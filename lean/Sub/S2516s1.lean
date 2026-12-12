import Mathlib
import Audit.A2516
import Audit.A2516s1

set_option autoImplicit false

namespace Sub.S2516s1

theorem solution : Audit.A2516.claim_1 ↔ Audit.A2516s1.claim_1 := by
  constructor
  · intro h
    exact (Audit.A2516.refute_claim_1 h).elim
  · intro h
    exfalso
    have hlog : PowerSeries.constantCoeff (Audit.A2516s1.logLamDivTSer 1) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      norm_num [Audit.A2516s1.logLamDivTSer, Audit.A2516s1.fallR, PowerSeries.coeff_mk]
    have hone : PowerSeries.constantCoeff (Audit.A2516s1.onePlusPow 0) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      norm_num [Audit.A2516s1.onePlusPow, Audit.A2516s1.fallR, PowerSeries.coeff_mk]
    have ht : PowerSeries.constantCoeff (Audit.A2516s1.tOverLogSer 1) = 1 := by
      rw [Audit.A2516s1.tOverLogSer, PowerSeries.constantCoeff_inv, hlog, inv_one]
    have hed : PowerSeries.constantCoeff Audit.A2516s1.expDiffDivSer = 2 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      norm_num [Audit.A2516s1.expDiffDivSer, PowerSeries.coeff_mk]
    have heinv : PowerSeries.constantCoeff (Audit.A2516s1.expDiffDivSer⁻¹) = 1 / 2 := by
      rw [PowerSeries.constantCoeff_inv, hed]
      norm_num
    have hec : ∀ y : ℝ, PowerSeries.constantCoeff (Audit.A2516s1.expSer y) = 1 := by
      intro y
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      norm_num [Audit.A2516s1.expSer, PowerSeries.coeff_mk]
    have hb : Audit.A2516s1.bDeg 1 2 0 0 = 1 := by
      unfold Audit.A2516s1.bDeg
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [ht, hone]
    have hbern : ∀ y : ℝ, Audit.A2516s1.type2Bern y 0 = 1 / 2 := by
      intro y
      unfold Audit.A2516s1.type2Bern
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [heinv, hec]
    have hs00 : Audit.A2516s1.stirling2 0 0 = 1 := by
      norm_num [Audit.A2516s1.stirling2, Finset.sum_range_succ]
    have hs22 : Audit.A2516s1.stirling2 2 2 = 1 := by
      norm_num [Audit.A2516s1.stirling2, Finset.sum_range_succ]
    have ha := h 1 0 0 2 one_ne_zero (by norm_num)
    have h4 := ha.2.2.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero] at h4
    norm_num [hb, hs00, hs22, hbern] at h4

end Sub.S2516s1
