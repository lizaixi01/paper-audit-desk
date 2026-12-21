import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s35

def claim_1 : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (a : PNat → G),
    (∀ m n : PNat, a (m + n) = a m * a n) →
    ∃ H : Subgroup G, (H : Set G) = closure (Set.range a)

end Audit.A3307s35
