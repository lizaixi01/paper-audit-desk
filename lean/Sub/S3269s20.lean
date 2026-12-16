import Mathlib
import Audit.A3269
import Audit.A3269s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3269s20

theorem solution : Audit.A3269.claim_20 ↔ Audit.A3269s20.claim_1 := by
  constructor
  · intro h
    have h3 := h (ZMod 3) 3 1 (by decide) (by decide)
    have hcontra : ¬ ((Fintype.card (ZMod 3) : ℤ) * ((Audit.A3269.numS 1 0 (Audit.A3269.nzS (ZMod 3)) : ℤ) - Audit.A3269.numS (1 - 1) 0 (Audit.A3269.nzS (ZMod 3))) ≥ ((Fintype.card (ZMod 3) - 1).choose 1 : ℤ) - (Fintype.card (ZMod 3) - 1).choose (1 - 1) - ((Fintype.card (ZMod 3) : ℤ) - 1) * (((Fintype.card (ZMod 3) / 3 - 1).choose (1 / 3) : ℤ) - (Fintype.card (ZMod 3) / 3 - 1).choose ((1 - 1) / 3))) := by
      decide
    cases hcontra h3
  · intro h F p k hk1 hk2
    have h2 := (h (ZMod 2)).2
    have hsum : (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) = 1 := by
      decide
    have hcontra : ¬ (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) = 0 := by
      rw [hsum]
      decide
    cases hcontra h2

end Sub.S3269s20
