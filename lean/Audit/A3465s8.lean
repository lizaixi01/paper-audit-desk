import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s8

def edgeCount {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : ℕ :=
  ((X.product Y).filter (fun p => G.Adj p.1 p.2)).card

def degreeTo {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (U : Finset V) : ℕ :=
  (U.filter (fun u => G.Adj v u)).card

def inducedEdgeCount {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : ℕ :=
  edgeCount G U U / 2

noncomputable def edgeDensity {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : ℝ :=
  (edgeCount G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

def IsEpsilonRegular {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (U W : Finset V) : Prop :=
  0 < ε ∧ U.Nonempty ∧ W.Nonempty ∧
  ∀ X Y : Finset V, X ⊆ U → Y ⊆ W →
    ε * (U.card : ℝ) ≤ (X.card : ℝ) →
    ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
    abs (edgeDensity G X Y - edgeDensity G U W) ≤ ε

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C : Finset V) (ε β : ℝ) (n : ℕ),
    IsEpsilonRegular G ε A B →
    IsEpsilonRegular G ε B C →
    β ≤ edgeDensity G A B →
    β ≤ edgeDensity G B C →
    ε < β / 50 →
    A ∩ B = ∅ →
    A ∩ C = ∅ →
    B ∩ C = ∅ →
    A.card = n →
    C.card = n →
    (inducedEdgeCount G B : ℝ) ≥ (B.card : ℝ) ^ 2 / 5 →
    ∃ x y : V,
      x ∈ B ∧ y ∈ B ∧ G.Adj x y ∧
      (β - ε) * (n : ℝ) ≤ (degreeTo G x A : ℝ) ∧
      (β - ε) * (n : ℝ) ≤ (degreeTo G y C : ℝ)

end Audit.A3465s8
