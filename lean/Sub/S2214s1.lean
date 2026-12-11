import Mathlib
import Audit.A2214
import Audit.A2214s1

set_option autoImplicit false

namespace Sub.S2214s1

theorem solution : Audit.A2214.claim_1 ↔ Audit.A2214s1.claim_1 := by
  have h1 : ¬ Audit.A2214.claim_1 := Audit.A2214.refute_claim_1
  have h2 : ¬ Audit.A2214s1.claim_1 := by
    intro hEq
    have hEq2 : Audit.A2214s1.aperySet Audit.A2214s1.generated581112 5 = {0, 8, 11, 12, 16} := hEq
    have hmem : (16 : ℤ) ∈ Audit.A2214s1.aperySet Audit.A2214s1.generated581112 5 := by
      rw [hEq2]
      simp
    have hmem2 : (16 : ℤ) ∈ Audit.A2214s1.generated581112 ∧ (16 : ℤ) - 5 ∉ Audit.A2214s1.generated581112 := hmem
    apply hmem2.2
    show ∃ a b c d : ℕ, (16 : ℤ) - 5 = 5 * (a : ℤ) + 8 * (b : ℤ) + 11 * (c : ℤ) + 12 * (d : ℤ)
    exact ⟨0, 0, 1, 0, by norm_num⟩
  exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

end Sub.S2214s1
