import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s4

def IsKPlex (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, (P.filter (fun u => ¬ G.Adj v u)).card ≤ k

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k l : ℕ) (P : Finset V),
    1 ≤ k →
    1 ≤ l →
    2 * k - 1 ≤ l →
    IsKPlex V G k P →
    l ≤ P.card →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ((G.Adj u v →
        (l : ℤ) - 2 * (k : ℤ) ≤ ((P.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℤ)) ∧
       (¬ G.Adj u v →
        (l : ℤ) - 2 * (k : ℤ) + 2 ≤ ((P.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℤ)))

end Audit.A2755s4
