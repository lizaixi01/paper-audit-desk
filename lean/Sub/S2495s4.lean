import Mathlib
import Audit.A2495
import Audit.A2495s4

set_option autoImplicit false

namespace Sub.S2495s4

theorem solution : Audit.A2495.claim_4 ↔ Audit.A2495s4.claim_1 := by
  constructor
  · intro h p instP s n hs hn hp hgcd t ht
    letI : Fintype (GaloisField p s) := Fintype.ofFinite (GaloisField p s)
    have hcard : Fintype.card (GaloisField p s) = p ^ s := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p s (by omega)
    exact h p s n hp hs hn hgcd (GaloisField p s) hcard t ht
  · intro _
    exact Audit.A2495.prove_claim_4

end Sub.S2495s4
