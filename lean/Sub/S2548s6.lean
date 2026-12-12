import Mathlib
import Audit.A2548
import Audit.A2548s6

set_option autoImplicit false

namespace Sub.S2548s6

theorem solution : Audit.A2548.claim_6 ↔ Audit.A2548s6.claim_1 := by
  unfold Audit.A2548.claim_6 Audit.A2548s6.claim_1
  constructor
  · intro h6 p u hp h3 hodd hcop
    have hfin := h6 p hp h3 u hcop
    have hcoe : ((Finset.range p).image (fun t => Audit.A2548.eulerQ (2 * p) (u + 2 * t * p)) : Set ℕ) = ((Finset.range p).image (fun l => 2 * l) : Set ℕ) := by
      rw [hfin]
    rw [Finset.coe_image, Finset.coe_image, Finset.coe_range] at hcoe
    simp only [Audit.A2548.eulerQ, Audit.A2548s6.eulerQuotient] at hcoe ⊢
    exact hcoe
  · intro h1 p hp h3 u hcop
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hset := h1 p u hp h3 hodd hcop
    simp only [Audit.A2548.eulerQ, Audit.A2548s6.eulerQuotient] at hset ⊢
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_range]
    exact hset

end Sub.S2548s6
