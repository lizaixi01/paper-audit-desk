import Mathlib

set_option autoImplicit false

namespace Audit.A2192s2

def isStarGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V, ∀ u v : V, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)

def aAlphaMatrix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Matrix V V ℝ :=
  α • Matrix.diagonal (fun v => (G.degree v : ℝ)) + (1 - α) • Matrix.of (fun i j => if G.Adj i j then (1 : ℝ) else 0)

noncomputable def spectralRad {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Matrix V V ℝ) : ℝ :=
  if h : M.IsHermitian then Finset.univ.sup' ⟨Classical.arbitrary V, Finset.mem_univ _⟩ h.eigenvalues else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree → Fintype.card V = n → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      spectralRad (aAlphaMatrix G α) ≤ (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 ∧
      (spectralRad (aAlphaMatrix G α) = (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 ↔ isStarGraph G)

end Audit.A2192s2
