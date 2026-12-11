import Mathlib

set_option autoImplicit false

namespace Audit.A1746s2

def IsKMatching {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (β : Finset (Fin n × Fin n)) : Prop :=
  β.card = k ∧
    (∀ p ∈ β, p.1 < p.2 ∧ G.Adj p.1 p.2) ∧
    (∀ p ∈ β, ∀ q ∈ β, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

open Classical in
noncomputable def bSombor {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  ∑ β ∈ Finset.univ.filter (fun β => IsKMatching G k β),
    ∏ p ∈ β,
      (Real.sqrt ((G.degree p.1 : ℝ) ^ 2 + (G.degree p.2 : ℝ) ^ 2)) ^ 2

open Classical in
noncomputable def somborMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if G.Adj i j then
      Real.sqrt ((G.degree i : ℝ) ^ 2 + (G.degree j : ℝ) ^ 2)
    else
      0

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Colorable 2 →
    (somborMatrix G).charpoly =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ k * bSombor G k) *
          Polynomial.X ^ (n - 2 * k)

end Audit.A1746s2
