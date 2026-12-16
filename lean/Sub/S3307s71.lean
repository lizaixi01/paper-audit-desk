import Mathlib
import Audit.A3307
import Audit.A3307s71

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s71

theorem solution : Audit.A3307.claim_71 ↔ Audit.A3307s71.claim_1 := by
  constructor
  · intro h G _ A g
    by_cases hc : Countable G
    · haveI := hc
      exact h G A g
    · ext x
      show x * g ∈ A ↔ {k | x * k ∈ A} ∈ (pure g : Ultrafilter G)
      simp only [Ultrafilter.mem_pure, Set.mem_setOf_eq]
  · intro h G _ _ A g
    exact h G A g

end Sub.S3307s71
