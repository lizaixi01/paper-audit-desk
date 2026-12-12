import Mathlib
import Audit.A2400
import Audit.A2400s1

set_option autoImplicit false

namespace Sub.S2400s1

theorem solution : Audit.A2400.claim_1 ↔ Audit.A2400s1.claim_1 := by
  have hfloor : ⌊(((7 : ℤ) : ℚ) - 1) / 2⌋ = 3 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hceil : ⌈(((7 : ℤ) : ℚ) - 1) / 2⌉ = 3 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  have h1 : Audit.A2400s1.halfFloorNat 7 = 3 := congrArg Int.toNat hfloor
  have h2 : Audit.A2400s1.halfCeilNat 7 = 3 := congrArg Int.toNat hceil
  have h3 : Int.toNat ((1 : ℤ) + 2) = 3 := rfl
  have hbad : ¬ Audit.A2400s1.claim_1 := by
    intro h
    have hspec := h 7 1 1 (by decide) (by decide) (by decide)
    have hlam : Audit.A2400s1.lamSub (Audit.A2400s1.halfFloorNat 7) (Audit.A2400s1.halfCeilNat 7) = Audit.A2400s1.lamSub (Int.toNat ((1 : ℤ) + 2)) (Int.toNat ((1 : ℤ) + 2)) := by
      rw [h1, h2, h3]
    have hpair := hspec.2.mp hlam
    have hfirst : (1 : ℤ) = ⌊(((7 : ℤ) : ℚ) - 1) / 2⌋ := congrArg Prod.fst hpair
    rw [hfloor] at hfirst
    have hne : (1 : ℤ) ≠ 3 := by norm_num
    exact hne hfirst
  constructor
  · intro h
    exact absurd h Audit.A2400.refute_claim_1
  · intro h
    exact absurd h hbad

end Sub.S2400s1
