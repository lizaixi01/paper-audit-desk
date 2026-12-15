import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s7

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj], T.IsTree →
    2 * Fintype.card V - 2 = 2 * T.edgeFinset.card ∧
    2 * T.edgeFinset.card = ∑ v : V, T.degree v

end Audit.A3506s7
