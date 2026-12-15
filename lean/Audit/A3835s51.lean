import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s51

noncomputable def adjMatReal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0

noncomputable def adjHermitianReal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (adjMatReal G).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, adjMatReal, Matrix.of_apply, star_trivial]
  by_cases h : G.Adj i j
  · have h2 : G.Adj j i := (G.adj_comm i j).mp h
    rw [if_pos h2, if_pos h]
  · have h2 : ¬ G.Adj j i := fun hj => h ((G.adj_comm j i).mp hj)
    rw [if_neg h2, if_neg h]

noncomputable def muGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  ⨆ v : V, (adjHermitianReal G).eigenvalues v

noncomputable def degreeCard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => G.Adj v w)).card

noncomputable def deltaGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun v => degreeCard G v)

noncomputable def commonNeighboursCard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

def bookFree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → commonNeighboursCard G u v ≤ k

def completeBipartiteFree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → commonNeighboursCard G u v ≤ l

def claim_1 : Prop :=
  ∀ (n k l Δ : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = n →
    k ≤ l →
    l ≤ Δ →
    deltaGraph G = Δ →
    G.Connected →
    bookFree G k →
    completeBipartiteFree G l →
    muGraph G ≤ ((k : ℝ) - (l : ℝ) + Real.sqrt (((k : ℝ) - (l : ℝ)) ^ 2 + 4 * (Δ : ℝ) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3835s51
