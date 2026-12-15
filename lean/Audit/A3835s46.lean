import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s46

def AdjVal {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) : ℝ := if G.Adj i j then 1 else 0

def VertDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u : V, if G.Adj v u then 1 else 0

def IsMaxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℝ) : Prop :=
  (∀ v : V, ((VertDeg G v : ℕ) : ℝ) ≤ Δ) ∧
    ∃ v : V, ((VertDeg G v : ℕ) : ℝ) = Δ

def IsSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : Prop :=
  ∃ x : V → ℝ,
    (∀ i : V, 0 < x i) ∧
    (∀ i : V, ∑ j : V, AdjVal G i j * x j = μ * x i)

def NoBook {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v →
    ¬ ∃ s : Finset V, s.card = k + 1 ∧
      ∀ w ∈ s, G.Adj u w ∧ G.Adj v w

def NoCompleteBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) : Prop :=
  ∀ u v : V, u ≠ v →
    ¬ ∃ s : Finset V, s.card = l + 1 ∧
      (∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∧
        (∀ w ∈ s, ∀ z ∈ s, ¬ G.Adj w z)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n k l : ℕ) (μ Δ : ℝ),
    Fintype.card V = n →
    0 ≤ k → k ≤ l →
    IsMaxDegree G Δ →
    NoBook G k →
    NoCompleteBipartite G l →
    G.Connected →
    IsSpectralRadius G μ →
    μ = Δ →
    Δ ≤ ((k : ℝ) - (l : ℝ) + 1 +
      Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 +
        4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    Δ ^ 2 - Δ * ((k : ℝ) - (l : ℝ) + 1) ≤ (l : ℝ) * ((n : ℝ) - 1) ∧
      ∀ v : V, ((VertDeg G v : ℕ) : ℝ) = Δ

end Audit.A3835s46
