import Mathlib

set_option autoImplicit false

namespace Audit.A2192s9

noncomputable def adjMatrixReal {V : Type} (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v => if G.Adj u v then (1 : ℝ) else 0

noncomputable def degreeNat {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {u // G.Adj v u}

noncomputable def degreeMatrixReal {V : Type} [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v => (degreeNat G v : ℝ)

noncomputable def aAlphaMatrix {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ :=
  α • degreeMatrixReal G + (1 - α) • adjMatrixReal G

noncomputable def spectralRadiusReal {V : Type} [Fintype V]
    (M : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, ∃ x : V → ℂ, x ≠ 0 ∧
    (M.map fun t : ℝ => (t : ℂ)).mulVec x = μ • x ∧ r = ‖μ‖}

noncomputable def GraphRegular {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, degreeNat G u = degreeNat G v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ) (α : ℝ),
    (∀ v : V, degreeNat G v ≤ Δ) → (∃ v : V, degreeNat G v = Δ) →
    0 ≤ α → α ≤ 1 →
    (spectralRadiusReal (adjMatrixReal G) ≤ spectralRadiusReal (aAlphaMatrix G α) ∧
      spectralRadiusReal (aAlphaMatrix G α) ≤ (Δ : ℝ)) ∧
    (spectralRadiusReal (aAlphaMatrix G α) = (Δ : ℝ) → α = 1 ∨ GraphRegular G)

end Audit.A2192s9
