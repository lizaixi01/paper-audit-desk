import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s19

def claim_1 : Prop :=
  ∀ (α : Type*) [TopologicalSpace α] [DiscreteTopology α]
    (G : Set (α → α)) (n : ℕ) (c : Fin n → α),
    IsOpen {f : α → α | (∀ i, f (c i) = c i)}

end Audit.A3422s19
