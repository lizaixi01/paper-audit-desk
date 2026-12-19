import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259s1

noncomputable def edgeFraction {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) : ℝ := by
  classical
  exact (((A.product B).filter (fun p => G.Adj p.1 p.2)).card : ℝ) /
    ((A.card : ℝ) * (B.card : ℝ))

def regularPair {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ)
    (A B : Finset (Fin n)) : Prop :=
  ∀ A' B' : Finset (Fin n), A' ⊆ A → B' ⊆ B →
    ε * (A.card : ℝ) ≤ (A'.card : ℝ) →
    ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
    |edgeFraction G A' B' - edgeFraction G A B| ≤ ε

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 0 < K₀ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ (K : ℕ) (V : Fin K → Finset (Fin n)) (bad : Finset (Fin K × Fin K)),
        K ≤ K₀ ∧
        (∀ i, (V i).Nonempty) ∧
        (∀ v : Fin n, ∃! i : Fin K, v ∈ V i) ∧
        (∀ i j, (V i).card ≤ (V j).card + 1) ∧
        (bad.card : ℝ) ≤ ε * (K : ℝ) ^ 2 ∧
        ∀ i j, (i, j) ∉ bad → regularPair G ε (V i) (V j)

end Audit.A4259s1
