import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8980

open Classical

noncomputable def BiDenseSubset {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N))
    (eps rho : ℝ) : Prop :=
  ∀ A B : Finset (Fin N), A ⊆ U → B ⊆ U → Disjoint A B → A.Nonempty → B.Nonempty →
    eps * (U.card : ℝ) ≤ (A.card : ℝ) → eps * (U.card : ℝ) ≤ (B.card : ℝ) →
    rho ≤ (G.edgeDensity A B : ℝ)

noncomputable def DenseGraph {N : ℕ} (G : SimpleGraph (Fin N)) (alpha beta rho : ℝ)
    (Delta : ℕ) : Prop :=
  ∃ (t : ℕ) (S : Fin t → Finset (Fin N)) (d : Fin t → ℕ),
    (∀ i, alpha * (N : ℝ) ≤ ((S i).card : ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∑ i, d i) + t = Delta + 1 ∧
    (∀ i, BiDenseSubset G (S i) (rho ^ (2 * d i)) rho) ∧
    (∀ i j, i < j → ∀ v, v ∈ S i →
      (1 - beta) * ((S j).card : ℝ) ≤ (((G.neighborFinset v) ∩ (S j)).card : ℝ))

def claim_1 : Prop :=
  ∀ (N n Delta : ℕ) (rho alpha : ℝ) (G : SimpleGraph (Fin N)),
    0 < rho →
    rho ≤ 1 / 30 →
    0 < alpha →
    0 < Delta →
    4 * (2 / rho) ^ (2 * Delta) * alpha⁻¹ * (n : ℝ) ≤ (N : ℝ) →
    DenseGraph G alpha (1 / (2 * (Delta : ℝ))) rho Delta →
    ∀ H : SimpleGraph (Fin n), H.maxDegree ≤ Delta → SimpleGraph.IsContained H G

end Audit.A8980
