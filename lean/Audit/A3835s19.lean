import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s19

open scoped Classical in
noncomputable def adjMatrixC (n : ℕ) (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

open scoped Classical in
noncomputable def adjMu (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
    Matrix.mulVec (adjMatrixC n G) v = x • v}

open scoped Classical in
noncomputable def graphSize (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeFinset.card

open scoped Classical in
def hasDegreeCounts (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  (Finset.univ.filter (fun v => G.degree v = n - 1)).card = n - 2 ∧
  (Finset.univ.filter (fun v => G.degree v = n - 2)).card = 2

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    hasDegreeCounts n G →
    adjMu n G - (2 * (graphSize n G : ℝ)) / (n : ℝ) >
      1 / (2 * (graphSize n G : ℝ) + 2 * (n : ℝ))

end Audit.A3835s19
