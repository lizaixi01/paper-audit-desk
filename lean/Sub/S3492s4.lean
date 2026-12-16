import Mathlib
import Audit.A3492
import Audit.A3492s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3492s4

theorem solution : Audit.A3492.claim_4 ↔ Audit.A3492s4.claim_1 := by
  constructor
  · intro hA k Q E
    have hspec := hA (α := ℕ) 2 {0, 1} [2] (by norm_num) (Or.inr (by decide))
    have hm : Audit.A3492.markerExpectedCost 2 ({0, 1} : Finset ℕ) ∅ [2] = 1 := by
      norm_num [Audit.A3492.markerExpectedCost]
    have hc : Audit.A3492.cleanCount 2 ({0, 1} : Finset ℕ) [2] = 1 := by
      norm_num [Audit.A3492.cleanCount, Audit.A3492.cleanCountFrom, Audit.A3492.phaseStep]
    have hh : Audit.A3492.harmonicNum 2 = 3 / 2 := by
      norm_num [Audit.A3492.harmonicNum, Finset.sum_range_succ]
    rw [hm, hc, hh] at hspec
    have hinst : (1 : ℝ) = (1 : ℝ) * Audit.A3492s4.harmK 2 := by
      have hhk : Audit.A3492s4.harmK 2 = 3 / 2 := by
        norm_num [Audit.A3492s4.harmK, Finset.sum_range_succ]
      rw [hhk]
      linarith [hspec]
    linarith [hinst]
  · intro hB α inst k C0 σ hk hC
    have h := hB k (Audit.A3492.cleanCount k C0 σ) (Audit.A3492.markerExpectedCost k C0 ∅ σ)
    simpa [Audit.A3492.harmonicNum, Audit.A3492s4.harmK] using h

end Sub.S3492s4
