import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11125s1

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (t : ℕ) (d : Fin t → ℕ),
    (∑ i, d i) + t = H.maxDegree + 1 →
      ∃ c : V → Fin t, ∀ v : V,
        ((H.neighborFinset v).filter (fun w => c w = c v)).card ≤ d (c v)

end Audit.A11125s1
