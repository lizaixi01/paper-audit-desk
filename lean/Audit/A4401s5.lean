import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4401s5

abbrev EdgePair (n : ℕ) := Sym2 (Fin n)

def PositiveWeights {n : ℕ} (G : SimpleGraph (Fin n)) (w : EdgePair n → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, 0 < w e

noncomputable def weight {n : ℕ} (w : EdgePair n → ℝ) (C : Finset (EdgePair n)) : ℝ :=
  ∑ e ∈ C, w e

def Split {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ) (C : Finset (EdgePair n)) : Prop :=
  1 ≤ h ∧ (↑C : Set (EdgePair n)) ⊆ G.edgeSet ∧
  Nat.card (G.deleteEdges (↑C : Set (EdgePair n))).ConnectedComponent =
    Nat.card G.ConnectedComponent + (h-1)

def Minimum {n : ℕ} (G : SimpleGraph (Fin n)) (w : EdgePair n → ℝ)
    (h : ℕ) (C : Finset (EdgePair n)) : Prop :=
  Split G h C ∧ ∀ D, Split G h D → weight w C ≤ weight w D

def Iteration {n q : ℕ} (G : SimpleGraph (Fin n)) (w : EdgePair n → ℝ) (h : Fin q → ℕ)
    (C : Fin q → Finset (EdgePair n)) : Prop :=
  ∀ i, Minimum (G.deleteEdges (↑((Finset.Iio i).biUnion C) : Set (EdgePair n))) w (h i) (C i)

noncomputable def f (k h : ℕ) : ℝ := (2 - (h:ℝ) / k) * ((h:ℝ) - 1) / ((k:ℝ) - 1)

def claim_1 : Prop :=
  ∀ (n q k : ℕ) (G : SimpleGraph (Fin n)) (w : EdgePair n → ℝ) (h : Fin q → ℕ),
    PositiveWeights G w → 1 ≤ q → (∀ i, 2 ≤ h i) → Monotone h →
    (∑ i, (h i - 1)) ≤ k - 1 →
    ∀ C S, Iteration G w h C → Split G k S →
      weight w (Finset.univ.biUnion C) ≤ (∑ i, f k (h i)) * weight w S

end Audit.A4401s5
