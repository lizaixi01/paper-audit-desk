import Mathlib

set_option autoImplicit false

namespace Audit.A1671s1

noncomputable def aAlphaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Matrix V V ℝ :=
  fun i j =>
    (if i = j then α * (G.degree i : ℝ) else 0) +
      (1 - α) * (if G.Adj i j then (1 : ℝ) else 0)

noncomputable def matrixSpectralRadius {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧
    ∃ μ : ℝ, M.mulVec x = μ • x ∧ r = |μ|}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (α : ℝ),
    G.IsTree →
    (∀ v : V, G.degree v ≤ Δ) →
    (∃ v : V, G.degree v = Δ) →
    (0 ≤ α ∧ α ≤ 1) →
    matrixSpectralRadius (aAlphaMatrix G α) <
      α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1)

end Audit.A1671s1
