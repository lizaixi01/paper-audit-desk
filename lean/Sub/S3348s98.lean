import Mathlib
import Audit.A3348
import Audit.A3348s98

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s98

theorem solution : Audit.A3348.claim_98 ↔ Audit.A3348s98.claim_1 := by
  constructor
  · intro hA
    have heq :=
      hA (F := ZMod 3) (b := 1) 0 (by norm_num)
    have heq' :
        Audit.A3348.numS 1 (1 : ZMod 3) (Audit.A3348.nzS (ZMod 3)) =
          Audit.A3348.numS 2 (1 : ZMod 3) (Audit.A3348.nzS (ZMod 3)) := by
      simpa using heq
    have hleft :
        Audit.A3348.numS 1 (1 : ZMod 3) (Audit.A3348.nzS (ZMod 3)) = 1 := by
      decide
    have hright :
        Audit.A3348.numS 2 (1 : ZMod 3) (Audit.A3348.nzS (ZMod 3)) = 0 := by
      decide
    have hbad : (1 : ℕ) = 0 := by
      rw [hleft, hright] at heq'
      exact heq'
    cases hbad
  · intro hB
    have hpair := hB (F := ZMod 2)
    have hnz :
        (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) = 0 := hpair.2
    have hval :
        (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) = 1 := by
      decide
    have hbad : (1 : ZMod 2) = 0 := hval.symm.trans hnz
    cases hbad

end Sub.S3348s98
