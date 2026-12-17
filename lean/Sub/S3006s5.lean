import Mathlib
import Audit.A3006
import Audit.A3006s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s5

private theorem g_agrees (n k : ℕ) :
    Audit.A3006s5.g n k = Audit.A3006.gval n k := by
  simp [Audit.A3006s5.g, Audit.A3006.gval]

private theorem exceptional_iff (n k : ℕ) :
    (n, k) ∈ ({(5, 2), (6, 2)} : Set (ℕ × ℕ)) ↔
      (n = 5 ∧ k = 2) ∨ (n = 6 ∧ k = 2) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]

theorem solution : Audit.A3006.claim_5 ↔ Audit.A3006s5.claim_1 := by
  unfold Audit.A3006.claim_5 Audit.A3006s5.claim_1
  constructor
  · intro h n k hn hk hex
    have hk' : 2 ≤ k := by omega
    have hne := fun he => hex ((exceptional_iff n k).2 he)
    have hi := (h k n hk' hn).resolve_right hne
    simpa only [g_agrees, Audit.A3006s5.h_2, Audit.A3006.h2val] using hi
  · intro h k n hk hn
    by_cases hex : (n = 5 ∧ k = 2) ∨ (n = 6 ∧ k = 2)
    · exact Or.inr hex
    · have hk' : 5 ≤ 2 * k + 1 := by omega
      have hne := fun he => hex ((exceptional_iff n k).1 he)
      exact Or.inl (by
        simpa only [g_agrees, Audit.A3006s5.h_2, Audit.A3006.h2val] using h n k hn hk' hne)

end Sub.S3006s5
