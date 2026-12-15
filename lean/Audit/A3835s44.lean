import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s44

def bookFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ k

noncomputable def adjacencyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if G.Adj i j then 1 else 0

def IsMaxAdjacencyEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : Prop :=
  IsGreatest {x : ℝ | ∃ w : V → ℝ, w ≠ 0 ∧
    (adjacencyMatrix G).mulVec w = x • w} μ

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n k l Δ : ℕ) (μ : ℝ),
    Fintype.card V = n →
    0 ≤ k → k ≤ l →
    G.maxDegree = Δ →
    bookFree G k →
    G.CliqueFree (l + 2) →
    IsMaxAdjacencyEigenvalue G μ →
    μ ≤ min (Δ : ℝ)
      (((k : ℝ) - l + 1 +
        Real.sqrt (((k : ℝ) - l + 1) ^ 2 + 4 * l * ((n : ℝ) - 1))) / 2)

end Audit.A3835s44
