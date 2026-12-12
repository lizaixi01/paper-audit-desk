import Mathlib

set_option autoImplicit false

namespace Audit.A2157s9

noncomputable def adjMat {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def degMat {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal fun v => (G.degree v : ℝ)

noncomputable def aAlphaMat {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Matrix V V ℝ :=
  α • degMat G + (1 - α) • adjMat G

noncomputable def specRad {V : Type} [DecidableEq V] [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup ((fun x : ℝ => |x|) '' spectrum ℝ M)

def graphRegular {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v w : V, G.degree v = G.degree w

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (α : ℝ),
    (∀ v : V, G.degree v ≤ Δ) →
    (∃ v : V, G.degree v = Δ) →
    α ∈ Set.Icc (0 : ℝ) 1 →
    ((specRad (adjMat G) ≤ specRad (aAlphaMat G α) ∧
      specRad (aAlphaMat G α) ≤ (Δ : ℝ)) ∧
     (specRad (aAlphaMat G α) = (Δ : ℝ) → (α = 1 ∨ graphRegular G)))

end Audit.A2157s9
