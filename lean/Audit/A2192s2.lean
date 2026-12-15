import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s2

noncomputable def AalphaMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact α • Matrix.diagonal (fun v => (G.degree v : ℝ)) + (1 - α) • G.adjMatrix ℝ

noncomputable def rhoAalpha {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun x : ℝ => |x|) '' {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = x • v})

def IsStarGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n, (∀ v : Fin n, v ≠ c → G.Adj c v) ∧
    ∀ u v : Fin n, u ≠ c → v ≠ c → ¬ G.Adj u v

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (T : SimpleGraph (Fin n)), T.IsTree →
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      rhoAalpha (AalphaMatrix T α) ≤
        (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 +
          4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 ∧
      (rhoAalpha (AalphaMatrix T α) =
        (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 +
          4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2 ↔ IsStarGraph T)

end Audit.A2192s2
