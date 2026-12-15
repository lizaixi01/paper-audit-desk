import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s43

def NoBook {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v →
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ k

def NoCompleteBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) : Prop :=
  ∀ u v : V, ¬ G.Adj u v → u ≠ v →
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ l

def IsMaxEigenvalue {V : Type*} [Fintype V] (A : Matrix V V ℝ) (μ : ℝ) : Prop :=
  (∃ x : V → ℝ, x ≠ 0 ∧
    ∀ v : V, (∑ w : V, A v w * x w) = μ * x v) ∧
  ∀ ν : ℝ, (∃ x : V → ℝ, x ≠ 0 ∧
    ∀ v : V, (∑ w : V, A v w * x w) = ν * x v) → ν ≤ μ

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k l : ℕ),
    Fintype.card V = n →
    k ≤ l →
    NoBook G k →
    NoCompleteBipartite G l →
    ∀ μ : ℝ, IsMaxEigenvalue (G.adjMatrix ℝ) μ →
      μ ≤ ((k : ℝ) - l + 1 +
        Real.sqrt (((k : ℝ) - l + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3835s43
