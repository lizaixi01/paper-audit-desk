import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s10

/-- Lemma 2.4. M is the largest normal subgroup of G contained in H. -/
def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    H ≠ ⊤ → IsCyclic H →
    H.normalCore.relIndex H < H.index ∧
      (H.index < Nat.card H → 1 < Nat.card H.normalCore)

end Audit.A4832s10
