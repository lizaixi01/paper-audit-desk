import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4401s2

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

def rest (k h : ℕ) : ℕ := (k-1) % (h-1)

def rounds (k h : ℕ) : ℕ :=
  (k-1) / (h-1) + if rest k h = 0 then 0 else 1

def schedule (k h : ℕ) (i : Fin (rounds k h)) : ℕ :=
  if i.val = 0 ∧ rest k h ≠ 0 then rest k h + 1 else h

noncomputable def correction (k h : ℕ) : ℝ :=
  ((h:ℝ) - 1 - rest k h) * rest k h / ((k:ℝ) * ((k:ℝ)-1))

def claim_1 : Prop :=
  (∀ k h : ℕ, 2 ≤ h → h ≤ k →
    IsLUB (Ratios k (schedule k h)) (2 - (h:ℝ) / k + correction k h)) ∧
  ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, ∀ k h : ℕ, k₀ ≤ k → 2 ≤ h → h ≤ k →
    |correction k h| ≤ A * ((h:ℝ)^2 / (k:ℝ)^2)

end Audit.A4401s2
