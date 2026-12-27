import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s4

def fact2EdgeCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ((A.product B).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def fact2Density {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℝ :=
  (fact2EdgeCount G A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

def fact2EpsRegular {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (eps : ℝ) (U W : Finset V) : Prop :=
  0 < eps ∧ U.Nonempty ∧ W.Nonempty ∧
    (∀ X Y : Finset V,
      X ⊆ U →
      Y ⊆ W →
      eps * (U.card : ℝ) ≤ (X.card : ℝ) →
      eps * (W.card : ℝ) ≤ (Y.card : ℝ) →
        |fact2Density G X Y - fact2Density G U W| ≤ eps)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (eps gamma : ℝ) (U W X Y : Finset V),
      fact2EpsRegular G eps U W →
      X ⊆ U →
      Y ⊆ W →
      eps < gamma →
      gamma * (U.card : ℝ) ≤ (X.card : ℝ) →
      gamma * (W.card : ℝ) ≤ (Y.card : ℝ) →
        fact2EpsRegular G (max (eps / gamma) (2 * eps)) X Y ∧
        |fact2Density G U W - fact2Density G X Y| ≤ eps

end Audit.A3465s4
