import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s39

noncomputable def adjacencyMatrix {α : Type} [Fintype α] (G : SimpleGraph α) :
    Matrix α α ℝ := by
  classical
  exact fun u v => if G.Adj u v then 1 else 0

noncomputable def vertexDegree {α : Type} [Fintype α] (G : SimpleGraph α)
    (u : α) : ℕ := by
  classical
  exact ∑ v : α, if G.Adj u v then 1 else 0

noncomputable def neighbors {α : Type} [Fintype α] (G : SimpleGraph α)
    (u : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun v => G.Adj u v)

noncomputable def rowSum {α : Type} [Fintype α] (M : Matrix α α ℝ)
    (u : α) : ℝ :=
  ∑ v : α, M u v

noncomputable def matrixC {α : Type} [Fintype α] (G : SimpleGraph α)
    (k l : ℤ) : Matrix α α ℝ := by
  classical
  let A := adjacencyMatrix G
  exact A ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) • A -
    (((Fintype.card α : ℝ) - 1) * (l : ℝ)) • (1 : Matrix α α ℝ)

def claim_1 : Prop :=
  ∀ {α : Type} [Fintype α] (G : SimpleGraph α) (u : α) (k l : ℤ),
    rowSum (matrixC G k l) u =
      (∑ v ∈ neighbors G u,
        ((vertexDegree G v : ℝ) - (k : ℝ) - 1)) -
        (((Fintype.card α : ℝ) - 1 - (vertexDegree G u : ℝ)) * (l : ℝ))

end Audit.A3835s39
