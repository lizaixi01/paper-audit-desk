import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s3

def edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ((X.product Y).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def edgeDensity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℝ :=
  (edgeCount G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

def epsilonRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (U W : Finset V) : Prop :=
  0 < ε ∧ U.Nonempty ∧ W.Nonempty ∧
    ∀ X Y : Finset V,
      X ⊆ U → Y ⊆ W →
      ε * (U.card : ℝ) ≤ (X.card : ℝ) →
      ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
      abs (edgeDensity G X Y - edgeDensity G U W) ≤ ε

def neighborCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (Y : Finset V) : ℕ :=
  (Y.filter (fun y => G.Adj v y)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (U W Y : Finset V),
    epsilonRegular G ε U W →
    Y ⊆ W →
    ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
    ∃ U' : Finset V,
      U' ⊆ U ∧
      (1 - ε) * (U.card : ℝ) ≤ (U'.card : ℝ) ∧
      ∀ v ∈ U',
        (edgeDensity G U W - ε) * (Y.card : ℝ) ≤ (neighborCount G v Y : ℝ)

end Audit.A3465s3
