import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s51

open Finset

def bipartition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ A ∪ B = univ ∧
    ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

noncomputable def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  open Classical in (univ.filter (G.Adj v)).card

noncomputable def incomingSecondLayer {V : Type} [Fintype V]
    (G : SimpleGraph V) (w v : V) : Finset V :=
  open Classical in univ.filter fun u => G.dist w u = 2 ∧ G.Adj u v

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (w : V),
    bipartition G A B → G.Connected → w ∈ A →
    (∀ x, vertexDegree G x ≤ vertexDegree G w) → 2 ≤ vertexDegree G w →
    ∀ v, G.dist w v = 1 →
      let Δ := (vertexDegree G w : ℝ)
      let d := (vertexDegree G v : ℝ)
      1 / (Δ * d) = ∑ _u ∈ incomingSecondLayer G w v, 1 / (Δ * d * (d - 1))

end Audit.A3757s51
