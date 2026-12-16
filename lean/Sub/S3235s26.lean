import Mathlib
import Audit.A3235
import Audit.A3235s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s26

theorem solution : Audit.A3235.claim_26 ↔ Audit.A3235s26.claim_1 := by
  constructor
  · intro h
    intro m n lam hpos
    by_cases hm : m = 0
    · subst hm
      have h1 := h 1 1 (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos)
      simpa [Audit.A3235.productR, Audit.A3235.rowMass, Audit.A3235.colMass] using h1
    · by_cases hn : n = 0
      · subst hn
        have h1 := h 1 1 (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos)
        simpa [Audit.A3235.productR, Audit.A3235.rowMass, Audit.A3235.colMass] using h1
      · letI : NeZero m := ⟨hm⟩
        letI : NeZero n := ⟨hn⟩
        simpa [Audit.A3235.productR, Audit.A3235.rowMass, Audit.A3235.colMass] using h m n lam hpos
  · intro h
    intro m n _hNm _hNn L hpos
    simpa [Audit.A3235.productR, Audit.A3235.rowMass, Audit.A3235.colMass] using h m n L hpos

end Sub.S3235s26
