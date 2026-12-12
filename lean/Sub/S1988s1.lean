import Mathlib
import Audit.A1988
import Audit.A1988s1

set_option autoImplicit false

namespace Sub.S1988s1

theorem solution : Audit.A1988.claim_1 ↔ Audit.A1988s1.claim_1 := by
  constructor
  · intro h
    exfalso
    have h2 : ∀ r : ℕ, 1 ≤ r →
        Audit.A1988.printedPathVertices r = Audit.A1988.printedGraphVertices r := h
    have h1 := h2 1 (by norm_num)
    norm_num [Audit.A1988.printedPathVertices, Audit.A1988.printedGraphVertices] at h1
  · intro h
    exfalso
    obtain ⟨G, v, _, hv, _, _⟩ := h 0
    obtain ⟨x, _⟩ := hv ⟨0, by norm_num⟩
    have hx := x.2
    omega

end Sub.S1988s1
