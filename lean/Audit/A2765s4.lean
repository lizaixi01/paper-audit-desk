import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s4

open scoped Classical

noncomputable def claimAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def claimEigenvalueSet {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℝ :=
  { x : ℝ | ∃ v : Fin n → ℝ, v ≠ (0 : Fin n → ℝ) ∧ ∀ i : Fin n,
      (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => claimAdjMatrix G i j * v j) = x * v i }

noncomputable def claimSpectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  if h : ∃ x : ℝ, x ∈ claimEigenvalueSet G then sSup (claimEigenvalueSet G) else 0

def claimIndependent {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u : Fin n, u ∈ S → ∀ v : Fin n, v ∈ S → ¬ G.Adj u v

noncomputable def claimIndependenceNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.sup
    (((Finset.univ : Finset (Fin n)).powerset).filter
      (fun S : Finset (Fin n) => claimIndependent G S))
    (fun S : Finset (Fin n) => S.card)

def claim_1 : Prop :=
  ∀ (n α : ℕ) (G : SimpleGraph (Fin n)),
    claimIndependenceNumber G = α →
    claimSpectralRadius G ≥ (((n + α - 1) / α : ℕ) : ℝ) - 1

end Audit.A2765s4
