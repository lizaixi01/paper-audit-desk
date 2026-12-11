import Mathlib

set_option autoImplicit false

namespace Audit.A2192s1

noncomputable def graphDegNat {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {u // G.Adj v u}

def treeMaxDegreeEq {V : Type} (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  (∀ v, graphDegNat G v ≤ Δ) ∧ (∃ v, graphDegNat G v = Δ)

noncomputable def adjRealMat {V : Type} (G : SimpleGraph V) : Matrix V V ℝ :=
  fun i j => @ite ℝ (G.Adj i j) (Classical.propDecidable (G.Adj i j)) 1 0

noncomputable def degDiagRealMat {V : Type} [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => (graphDegNat G v : ℝ))

noncomputable def aAlphaRealMat {V : Type} [DecidableEq V] (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ :=
  α • degDiagRealMat G + (1 - α) • adjRealMat G

noncomputable def specRadReal {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : ℝ :=
  sSup ((fun x : ℝ => |x|) '' spectrum ℝ M)

def claim_1 : Prop :=
  ∀ (Δ : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V),
      T.IsTree → treeMaxDegreeEq T Δ →
      specRadReal (aAlphaRealMat T α) <
        α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (S : SimpleGraph (Fin n)), S.IsTree ∧ treeMaxDegreeEq S Δ ∧
        α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1) - ε <
          specRadReal (aAlphaRealMat S α))

end Audit.A2192s1
