import Mathlib
import Audit.A3919
import Audit.A3919s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3919s18

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3919.claim_18 ↔ Audit.A3919s18.claim_1 := by
  constructor
  · intro h
    intro m n lam hpos
    by_cases hm : m = 0
    · subst hm
      have h1 := h 1 1 (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos)
      simpa [Audit.A3919.productR, Audit.A3919.rowMass, Audit.A3919.colMass] using h1
    · by_cases hn : n = 0
      · subst hn
        have h1 := h 1 1 (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos)
        simpa [Audit.A3919.productR, Audit.A3919.rowMass, Audit.A3919.colMass] using h1
      · letI : NeZero m := ⟨hm⟩
        letI : NeZero n := ⟨hn⟩
        simpa [Audit.A3919.productR, Audit.A3919.rowMass, Audit.A3919.colMass] using h m n lam hpos
  · intro h
    intro m n _hNm _hNn L hpos
    simpa [Audit.A3919.productR, Audit.A3919.rowMass, Audit.A3919.colMass] using h m n L hpos

end Sub.S3919s18
