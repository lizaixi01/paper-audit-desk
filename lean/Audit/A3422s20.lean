import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s20

structure ClosedUnaryMonoid (D : Type)
    [TopologicalSpace D] [TopologicalSpace (D → D)] where
  carrier : Set (D → D)
  id_mem : id ∈ carrier
  comp_closed : ∀ f g : D → D,
    f ∈ carrier → g ∈ carrier → g ∘ f ∈ carrier
  is_closed : IsClosed carrier
  domain_discrete : ∀ s : Set D, IsOpen s

def MinimalAbove {D : Type}
    [TopologicalSpace D] [TopologicalSpace (D → D)]
    (M N : ClosedUnaryMonoid D) : Prop :=
  M.carrier ⊂ N.carrier ∧
    ∀ K : ClosedUnaryMonoid D,
      M.carrier ⊂ K.carrier →
      K.carrier ⊆ N.carrier →
      K.carrier = N.carrier

def Generates {D : Type}
    [TopologicalSpace D] [TopologicalSpace (D → D)]
    (M N : ClosedUnaryMonoid D) (f : D → D) : Prop :=
  M.carrier ⊆ N.carrier ∧
    f ∈ N.carrier ∧
    ∀ K : ClosedUnaryMonoid D,
      M.carrier ⊆ K.carrier →
      f ∈ K.carrier →
      N.carrier ⊆ K.carrier

def claim_1 : Prop :=
  ∀ (D : Type)
    [TopologicalSpace D] [TopologicalSpace (D → D)]
    (M N : ClosedUnaryMonoid D),
    MinimalAbove M N → ∃ f : D → D, Generates M N f

end Audit.A3422s20
