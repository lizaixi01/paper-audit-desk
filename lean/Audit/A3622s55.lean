import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3622s55

noncomputable def muOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = x • v}

def deltaOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

def commonNbhdCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card

def noBook {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ u v : Fin n, G.Adj u v → commonNbhdCard G u v ≤ k

def noK2l1 {n : ℕ} (l : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ u v : Fin n, u ≠ v → commonNbhdCard G u v ≤ l

def claim_1 : Prop :=
  ∀ (n k l : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ l →
    G.Connected →
    noBook k G →
    noK2l1 l G →
    muOf G = ((k : ℝ) - (l : ℝ) + 1 + Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    muOf G < (deltaOf G : ℝ) →
    ((deltaOf G : ℤ) ^ 2 - (deltaOf G : ℤ) * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * ((n : ℤ) - 1)) ∧
    (∀ u : Fin n, ∑ v ∈ G.neighborFinset u, ((G.degree v : ℤ) - (k : ℤ) - 1) = ((n : ℤ) - (G.degree u : ℤ) - 1) * (l : ℤ)) ∧
    (∀ u v : Fin n, u ≠ v → (G.Adj u v → commonNbhdCard G u v = k) ∧ (¬ G.Adj u v → commonNbhdCard G u v = l))

end Audit.A3622s55
