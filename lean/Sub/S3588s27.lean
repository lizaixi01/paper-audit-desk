import Audit.A3588
import Audit.A3588s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3588s27

theorem exact_iff (X : Type) [MetricSpace X] :
    Audit.A3588.grExact {(Set.univ : Set X)} ↔ Audit.A3588s27.exactSpace X := by
  unfold Audit.A3588.grExact Audit.A3588s27.exactSpace
  constructor
  · intro h R hR ε hε
    obtain ⟨B,hB⟩ := h R hR ε hε
    exact ⟨B,hB Set.univ (Set.mem_singleton _)⟩
  · intro h R hR ε hε
    obtain ⟨B,hB⟩ := h R hR ε hε
    refine ⟨B,?_⟩
    intro W hW
    rw [Set.mem_singleton_iff] at hW
    subst W
    exact hB

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3588.claim_27 ↔ Audit.A3588s27.claim_1 := by
  unfold Audit.A3588.claim_27 Audit.A3588s27.claim_1
  constructor
  · intro h X _
    exact ⟨fun hg he => (h X).2 hg ((exact_iff X).mpr he),
      fun hA => (exact_iff X).mp ((h X).1 hA)⟩
  · intro h X _
    exact ⟨fun hA => (exact_iff X).mpr ((h X).2 hA),
      fun hg he => (h X).1 hg ((exact_iff X).mp he)⟩

end Sub.S3588s27
