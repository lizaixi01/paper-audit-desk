import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s11

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n k : ℕ),
    n = Fintype.card V →
    2 * k + 1 ≥ 5 →
    n ≥ 2 * k + 1 →
    ¬ G.IsBipartite →
    (n ^ 2 / 4 : ℕ) ≤ G.edgeSet.ncard →
    (G.edgeSet.ncard : ℚ) > ((n : ℚ) - 1) ^ 2 / 4 + 1

end Audit.A3006s11
