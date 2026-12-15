import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s9

def indepFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)

def biweightSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O E : Finset V) (lam mu : ℝ) : ℝ :=
  ∑ I ∈ indepFinsets G, mu ^ (I ∩ O).card * lam ^ (I ∩ E).card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N d : ℕ) (O E : Finset V) (lam mu : ℝ),
    0 < d →
    Fintype.card V = N →
    G.IsRegularOfDegree d →
    Disjoint O E →
    O ∪ E = Finset.univ →
    (∀ u ∈ O, ∀ v ∈ O, ¬ G.Adj u v) →
    (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) →
    0 ≤ lam →
    0 ≤ mu →
    biweightSum G O E lam mu ≤
      ((1 + mu) ^ d + (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s9
