import Mathlib
import Audit.A1794

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7711

open Audit.A1794

-- Use the complete set of odd k for each of the five parameter triples.
theorem parameterCases (t : ℕ × ℕ × ℕ) (ht : t ∈ parameterList) :
    ∀ k : Fin (t.2.1 * t.1 ^ t.2.2), k.val % 2 = 1 → valuationBranch t k.val := by
  simp only [parameterList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    unfold valuationBranch <;> decide +kernel

theorem prove_claim_1 : Audit.A1794.claim_1 := by
  intro t ht k hk
  exact parameterCases t ht ⟨k, hk⟩

end Sub.S7711
