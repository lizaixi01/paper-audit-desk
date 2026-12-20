import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8885s1

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ),
      α > (1 / 2 : ℝ) →
      ∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card V →
        (let A : Matrix V V ℝ :=
          α • G.degMatrix ℝ + (1 - α) • SimpleGraph.adjMatrix ℝ G
         let hA : A.IsHermitian := by
           dsimp [A]
           exact ((G.isHermitian_degMatrix ℝ).smul (show IsSelfAdjoint α from rfl)).add
             ((G.isHermitian_adjMatrix ℝ).smul
               (show IsSelfAdjoint (1 - α) from rfl))
         (∀ i : Fin (Fintype.card V), 1 ≤ i.val →
           hA.eigenvalues₀ i = α * (Fintype.card V : ℝ) - 1) ↔
         ∃ s : Finset V, s.card = k ∧
           ∀ v ∈ s, G.degree v = Fintype.card V - 1)

end Audit.A8885s1
