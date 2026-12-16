import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s2

structure PaperGraph (V : Type) [Fintype V] where
  Adj : V → V → Bool
  adj_symm : ∀ u v : V, Adj u v = Adj v u
  adj_irrefl : ∀ u : V, Adj u u = false

def pgIndependentSets {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter fun I => ∀ u ∈ I, ∀ v ∈ I, u = v ∨ G.Adj u v = false

noncomputable def pgPartitionFunction {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ pgIndependentSets G, lam ^ I.card

noncomputable def pgOccupancyFraction {V : Type} [Fintype V] [DecidableEq V] (G : PaperGraph V) (lam : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * lam * deriv (pgPartitionFunction G) lam / pgPartitionFunction G lam

def pgDegree {V : Type} [Fintype V] (G : PaperGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w = true).card

def pgRegular {V : Type} [Fintype V] (G : PaperGraph V) (d : ℕ) : Prop :=
  ∀ v : V, pgDegree G v = d

def pgVertexTransitive {V : Type} [Fintype V] (G : PaperGraph V) : Prop :=
  ∀ u v : V, ∃ p : V ≃ V, (∀ a b : V, G.Adj (p a) (p b) = G.Adj a b) ∧ p u = v

def pgBipartite {V : Type} [Fintype V] (G : PaperGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v = true → c u ≠ c v

noncomputable def treeEquation (d : ℕ) (lam a : ℝ) : Prop :=
  a / (lam * (1 - a)) = ((1 - 2 * a) / (1 - a)) ^ d

noncomputable def treeOccupancyFraction (d : ℕ) (lam : ℝ) : ℝ :=
  Classical.epsilon fun a : ℝ => treeEquation d lam a

def claim_1 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : PaperGraph V),
    pgRegular G d → pgVertexTransitive G → pgBipartite G →
    ∀ lam : ℝ, 0 < lam →
      pgOccupancyFraction G lam > treeOccupancyFraction d lam

end Audit.A3234s2
