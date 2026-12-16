import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4401s3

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

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : EdgePair n → ℝ), PositiveWeights G w →
    ∀ (h k : ℕ), 1 ≤ h → max 2 h ≤ k →
    ∀ C D, Minimum G w h C → Split G k D →
      weight w C / weight w D ≤ (2 - (h:ℝ) / k) * (((h:ℝ)-1) / ((k:ℝ)-1))

end Audit.A4401s3
