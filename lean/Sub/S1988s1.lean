import Mathlib
import Audit.A1988
import Audit.A1988s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1988s1

theorem solution : Audit.A1988.claim_1 ↔ Audit.A1988s1.claim_1 := by
  constructor
  · intro h r
    have hEq : 2 * r = 2 * (r + 1) := by
      have h1 := h 1 (le_refl 1)
      simp only [Audit.A1988.printedPathVertices, Audit.A1988.printedGraphVertices] at h1
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    subst hk
    exfalso
    omega
  · intro h r hr
    obtain ⟨G, v, hinj, hsurj, hadj, hcard⟩ := h r
    have hcardEq : Nat.card (Fin (2 * r)) = Nat.card (Fin (2 * (r + 1))) :=
      Nat.card_congr (Equiv.ofBijective v ⟨hinj, hsurj⟩)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcardEq
    simp only [Audit.A1988.printedPathVertices, Audit.A1988.printedGraphVertices]
    omega

end Sub.S1988s1
