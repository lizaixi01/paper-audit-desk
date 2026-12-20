import Audit.A4236
import Audit.A4236s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8718

-- The binder rotation is valid for any predicate, independently of (18).
theorem solution : Audit.A4236.claim_17 ↔ Audit.A4236s17.claim_1 := by
  have rotate (R : ℝ → ℝ → ℝ → ℝ → Prop) :
      (∀ a b c h, R a b c h) ↔ (∀ h a b c, R a b c h) :=
    ⟨fun f h a b c => f a b c h, fun f a b c h => f h a b c⟩
  -- Both versions reduce to this same conditional polynomial identity.
  exact rotate (fun a b c h =>
    c ≠ 0 → 0 < b^2 - a*c →
      let x := (c*h - b - Real.sqrt (b^2 - a*c))/c
      c/2*x^2 + (b-c*h)*x + (c/2*h^2-b*h+a) = 0)

end Sub.S8718
