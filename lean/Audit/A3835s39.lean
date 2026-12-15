import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s39

def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (k l : ℕ), k ≤ l → ∀ u : α,
    (∑ j, ((G.adjMatrix ℤ) ^ 2 - ((k : ℤ) + 1 - (l : ℤ)) • (G.adjMatrix ℤ) - (((Fintype.card α : ℤ) - 1) * (l : ℤ)) • (1 : Matrix α α ℤ)) u j)
      = (∑ v ∈ G.neighborFinset u, ((G.degree v : ℤ) - (k : ℤ) - 1)) - (((Fintype.card α : ℤ) - 1 - (G.degree u : ℤ)) * (l : ℤ))

end Audit.A3835s39
