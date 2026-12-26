import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3350s3

open scoped Classical

noncomputable def randic {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      (Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)))⁻¹)

def HasMinMaxDegree {n : ℕ} (G : SimpleGraph (Fin n)) (d D : ℕ) : Prop :=
  (∀ v : Fin n, d ≤ G.degree v) ∧
  (∃ v : Fin n, G.degree v = d) ∧
  (∀ v : Fin n, G.degree v ≤ D) ∧
  (∃ v : Fin n, G.degree v = D)

def IsBiregular {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  ∃ c : Fin n → Bool,
    (∀ u v : Fin n, G.Adj u v → c u ≠ c v) ∧
    (∀ v : Fin n, c v = true → G.degree v = a) ∧
    (∀ v : Fin n, c v = false → G.degree v = b) ∧
    (∃ v : Fin n, c v = true) ∧
    (∃ v : Fin n, c v = false)

def claim_1 : Prop :=
  ∀ (n d D : ℕ),
    0 < d → 0 < D → d < D →
      ∀ (G : SimpleGraph (Fin n)),
        HasMinMaxDegree G d D →
          (randic G ≥
              (Real.sqrt ((d : ℝ) * (D : ℝ)) /
                ((d : ℝ) + (D : ℝ))) * (n : ℝ) ∧
            (randic G =
                (Real.sqrt ((d : ℝ) * (D : ℝ)) /
                  ((d : ℝ) + (D : ℝ))) * (n : ℝ) →
              IsBiregular G d D))

end Audit.A3350s3
