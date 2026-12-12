import Mathlib
import Audit.A2347
import Audit.A2347s1

set_option autoImplicit false

namespace Sub.S2347s1

theorem solution : Audit.A2347.claim_1 ↔ Audit.A2347s1.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2347.refute_claim_1 h
  · intro h
    exfalso
    have v := (h 1 1 0).1
    have he : Finset.Icc (1 : ℕ) 0 = ∅ := by
      ext x
      constructor
      · intro hx
        exfalso
        simp only [Finset.mem_Icc] at hx
        have hx1 := hx.1
        have hx2 := hx.2
        omega
      · intro hx
        simp at hx
    simp [he] at v

end Sub.S2347s1
