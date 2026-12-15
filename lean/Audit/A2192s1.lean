import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s1

noncomputable def graphDeg {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (@Finset.filter V (fun u => G.Adj v u) (fun u => @Classical.propDecidable (G.Adj v u)) Finset.univ).card

noncomputable def graphAdjMatrix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  fun i j => @ite ℝ (G.Adj i j) (@Classical.propDecidable (G.Adj i j)) 1 0

noncomputable def aAlphaMat {V : Type} [Fintype V] [DecidableEq V] (α : ℝ) (G : SimpleGraph V) : Matrix V V ℝ :=
  α • Matrix.diagonal (fun v => (graphDeg G v : ℝ)) + (1 - α) • graphAdjMatrix G

noncomputable def spectralRadius {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : ℝ :=
  ⨆ lam : spectrum ℂ (M.map fun r : ℝ => (r : ℂ)), ‖(lam : ℂ)‖

def boundIsTight (α : ℝ) (Δ : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsTree ∧ (∀ v, graphDeg G v ≤ Δ) ∧ (∃ v, graphDeg G v = Δ) ∧
    α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1) - ε < spectralRadius (aAlphaMat α G)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (Δ : ℕ) (α : ℝ),
    G.IsTree → (∀ v, graphDeg G v ≤ Δ) → (∃ v, graphDeg G v = Δ) → 0 ≤ α → α ≤ 1 →
    spectralRadius (aAlphaMat α G) < α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1) ∧ boundIsTight α Δ

end Audit.A2192s1
