import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s4

open scoped Classical in
noncomputable def graphEigenvalues (n : ℕ) (G : SimpleGraph (Fin n)) : Fin n → ℝ :=
  let h : (G.adjMatrix ℝ).IsHermitian := by
    ext i k
    simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix, SimpleGraph.adj_comm]
  h.eigenvalues

open scoped Classical in
noncomputable def jthEigenvalueMultiplicity (n : ℕ) (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | j + 1 =>
      if hj : j < n then
        (Finset.univ.filter (fun i : Fin n => graphEigenvalues n G i = graphEigenvalues n G ⟨j, hj⟩)).card
      else 0

open scoped Classical in
def claim_1 : Prop :=
  ∀ j : ℕ, ∀ Δ : ℕ, ∃ C : ℝ, ∃ n0 : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.Connected → (∀ v : Fin n, G.degree v ≤ Δ) → n0 ≤ n →
    (jthEigenvalueMultiplicity n G j : ℝ) ≤ C * (n : ℝ) / Real.log (Real.log (n : ℝ))

end Audit.A3522s4
