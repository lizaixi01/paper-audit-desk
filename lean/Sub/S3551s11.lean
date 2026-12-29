import Mathlib
import Audit.A3551
import Audit.A3551s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s11

open Audit.A3551 Audit.A3551s11

private theorem norm {r q : ℕ} (w : cliqueIndex r q → ℤ) :
    absSumQ r q w < Nparam q ^ 2 ↔ (∑ Q, |w Q|) < (Nparam q : ℤ) ^ 2 := by
  rw [← Int.ofNat_lt]
  simp only [absSumQ, Nat.cast_sum, Int.natCast_natAbs, Nat.cast_pow]

theorem solution : Audit.A3551.claim_11 ↔ Audit.A3551s11.claim_1 := by
  constructor
  · intro h q r hr hq
    obtain ⟨w, hw, hn⟩ := h q r hr hq
    exact ⟨w, fun E hE => congrFun hw ⟨E, hE⟩, (norm w).mpr hn⟩
  · intro h q r hr hq
    obtain ⟨w, hw, hn⟩ := h q r hr hq
    exact ⟨w, funext (fun e => hw e.1 e.2), (norm w).mp hn⟩

end Sub.S3551s11
