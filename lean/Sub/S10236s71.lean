import Mathlib
import Audit.A10236
import Audit.A10236s71

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s71

theorem solution : Audit.A10236.claim_71 ↔ Audit.A10236s71.claim_1 := by
  constructor
  · intro hA
    rcases hA with ⟨hlen, hperf, hex, hdom⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p n k hin
      rcases hin with ⟨hk, hrow⟩
      rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        interval_cases k <;> norm_num [Audit.A10236s71.isisAcc, Audit.A10236s71.chooseRho]
    · intro p n k hin
      rcases hin with ⟨hk, hrow⟩
      rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · interval_cases k
        · have hp : Audit.A10236.performance (100, 20, 0, 755, 970, 1000) :=
            hperf (100, 20, 0, 755, 970, 1000) (by decide)
          have hnat : 755 ≤ 970 := hp.1
          have hrat : (755 : Rat) / 1000 ≤ (970 : Rat) / 1000 := by
            have hR : (755 : Rat) ≤ 970 := by exact_mod_cast hnat
            linarith
          simpa [Audit.A10236s71.sisAcc, Audit.A10236s71.lassoAcc,
            Audit.A10236s71.chooseRho] using hrat
        · norm_num [Audit.A10236s71.sisAcc, Audit.A10236s71.lassoAcc,
            Audit.A10236s71.chooseRho]
        · norm_num [Audit.A10236s71.sisAcc, Audit.A10236s71.lassoAcc,
            Audit.A10236s71.chooseRho]
        · norm_num [Audit.A10236s71.sisAcc, Audit.A10236s71.lassoAcc,
            Audit.A10236s71.chooseRho]
      · interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.lassoAcc, Audit.A10236s71.chooseRho]
      · interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.lassoAcc, Audit.A10236s71.chooseRho]
      · interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.lassoAcc, Audit.A10236s71.chooseRho]
      · interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.lassoAcc, Audit.A10236s71.chooseRho]
    · intro p n k hin
      rcases hin with ⟨hk, hrow⟩
      rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        interval_cases k <;> norm_num [Audit.A10236s71.lassoAcc,
          Audit.A10236s71.isisAcc, Audit.A10236s71.chooseRho]
    · intro p n k hin
      rcases hin with ⟨hk, hrow⟩
      rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.isisAcc, Audit.A10236s71.chooseRho]
    · intro n k hn hk
      rcases hn with rfl | rfl
      · interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.lassoAcc, Audit.A10236s71.chooseRho]
      · interval_cases k <;> norm_num [Audit.A10236s71.sisAcc,
          Audit.A10236s71.lassoAcc, Audit.A10236s71.chooseRho]
    · intro p n hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals norm_num [Audit.A10236s71.sisAcc, Audit.A10236s71.lassoAcc,
        Audit.A10236s71.chooseRho]
    · intro m p n k hm hin
      rfl
  · intro hB
    rcases hB with ⟨hI, hSL, hLI, hSI, hCross, hMono, hSel⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · intro r hr
      simp [Audit.A10236.tabFour] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hb := hSL 100 20 0 (by norm_num [Audit.A10236s71.inExampleOne,
            Audit.A10236s71.rowInTable])
        have hrat : (755 : Rat) / 1000 ≤ (970 : Rat) / 1000 := by
          simpa [Audit.A10236s71.sisAcc, Audit.A10236s71.lassoAcc,
            Audit.A10236s71.chooseRho] using hb
        have hNat : 755 ≤ 970 := by
          have hR : (755 : Rat) ≤ 970 := by linarith
          exact_mod_cast hR
        unfold Audit.A10236.performance
        exact ⟨hNat, by norm_num, by norm_num, by norm_num⟩
      all_goals norm_num [Audit.A10236.performance]
    · refine ⟨(100, 20, 0, 755, 970, 1000), by decide, ?_⟩
      norm_num
    · intro r hr h100
      simp [Audit.A10236.tabFour] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(1000, 20, 0, 205, 340, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 20, 1, 255, 555, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 20, 5, 145, 556, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 20, 9, 85, 220, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 50, 0, 990, 1000, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 50, 1, 960, 1000, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 50, 5, 870, 1000, 1000), by decide, by norm_num⟩
      · exact ⟨(1000, 50, 9, 860, 1000, 1000), by decide, by norm_num⟩
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100
      · cases h100

end Sub.S10236s71
