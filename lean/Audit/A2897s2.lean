import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s2

def claim_1 : Prop :=
  ∀ (n : ℕ), n ≥ 2 → Even n →
    ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (G : Fin (n / 2) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
        (∀ (i : Fin (n / 2)) (v : V), n / 2 ≤ (G i).degree v) →
        ∃ (M : SimpleGraph V) (φ : M.edgeSet → Fin (n / 2)),
          (∀ v : V, ∃! w : V, M.Adj v w) ∧
          Function.Bijective φ ∧
          ∀ e : M.edgeSet, (e : Sym2 V) ∈ (G (φ e)).edgeSet

end Audit.A2897s2
