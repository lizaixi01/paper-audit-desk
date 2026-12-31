import Mathlib
import Audit.A10236
import Audit.A10236s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s48

theorem solution : Audit.A10236.claim_48 ↔ Audit.A10236s48.claim_1 := by
  constructor
  · intro h
    rcases h with ⟨_, _, _, raw, hrawEq, hrawS, hrawQ⟩
    change some ((2000, 1256), (182, 1257)) = some raw at hrawEq
    injection hrawEq with hraw
    subst raw
    change (5 : ℕ) < 91 at hrawS
    change (1257 : ℚ) / 3304 > (1 : ℚ) / 3 at hrawQ
    unfold Audit.A10236s48.claim_1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · change (5 : ℚ) < 91
      exact_mod_cast hrawS
    · change (91 : ℚ) < 200
      norm_num
    · change (3304 : ℚ) / 3000 < (1257 : ℚ) / 1000
      linarith [hrawQ]
    · change (1257 : ℚ) / 1000 < (3304 : ℚ) / 1000
      norm_num
  · intro h
    unfold Audit.A10236s48.claim_1 at h
    rcases h with ⟨_, _, hs, _, hlsize, hlerr, hslt, _, hbet, _⟩
    unfold Audit.A10236.claim_48
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Audit.A10236.bestSIS Audit.A10236.simIIa
      decide
    · unfold Audit.A10236.bestSIS Audit.A10236.simIIb
      decide
    · unfold Audit.A10236.bestSIS Audit.A10236.simIIc
      decide
    · refine ⟨((2000, 1256), (182, 1257)), ?_, ?_, ?_⟩
      · rfl
      · change (5 : ℕ) < 91
        rw [hs, hlsize] at hslt
        exact_mod_cast hslt
      · change (1257 : ℚ) / 3304 > (1 : ℚ) / 3
        rw [hlerr] at hbet
        linarith [hbet]

end Sub.S10236s48
