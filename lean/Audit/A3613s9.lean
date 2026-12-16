import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s9

def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O E : Finset V) (lam mu : ℝ),
    Fintype.card V = N →
    (∀ v : V, Finset.card (Finset.univ.filter (fun w => G.Adj v w)) = d) →
    O ∪ E = Finset.univ →
    Disjoint O E →
    (∀ u ∈ O, ∀ v ∈ O, ¬ G.Adj u v) →
    (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) →
    0 ≤ lam →
    0 ≤ mu →
    (∑ I ∈ (Finset.univ : Finset (Finset V)).filter
      (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v),
      mu ^ ((I ∩ O).card : ℝ) * lam ^ ((I ∩ E).card : ℝ)) ≤
      ((1 + mu) ^ d + (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s9
