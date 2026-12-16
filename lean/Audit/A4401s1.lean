import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4401s1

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

def Ratios {q : ℕ} (k : ℕ) (h : Fin q → ℕ) : Set ℝ :=
  {v | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (w : EdgePair n → ℝ)
      (C : Fin q → Finset (EdgePair n)) (D : Finset (EdgePair n)),
    G.Connected ∧ PositiveWeights G w ∧ Iteration G w h C ∧ Minimum G w k D ∧
    v = weight w (Finset.univ.biUnion C) / weight w D}

def claim_1 : Prop :=
  ∀ (k q : ℕ) (h : Fin q → ℕ), 1 ≤ q → (∀ i, 2 ≤ h i) → Monotone h →
    (∑ i, (h i - 1)) = k - 1 →
    IsLUB (Ratios k h) (2 - (∑ i, ((h i).choose 2 : ℝ)) / (k.choose 2 : ℝ))

end Audit.A4401s1
