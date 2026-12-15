import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s14

noncomputable def edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ := by
  classical
  exact (G.edgeFinset.card : ℝ)

noncomputable def multipartiteEdgeCount {n p : ℕ}
    (c : Fin n → Fin p) : ℝ := by
  classical
  exact edgeCount {
    Adj := fun x y => x ≠ y ∧ c x ≠ c y
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨by
      intro x h
      exact h.1 rfl⟩
  }

noncomputable def turanEdgeCount (n p : ℕ) : ℝ := by
  classical
  exact sSup (Set.range fun c : Fin n → Fin p => multipartiteEdgeCount c)

def claim_1 : Prop :=
  ∀ (n p : ℕ), 1 ≤ p →
  ∀ (α : ℝ), 0 < α →
  ∀ (H : SimpleGraph (Fin n)),
    (∀ (s : Finset (Fin n)),
      (↑(s.card) : ℝ) = p + 1 →
      ¬ H.IsClique (s : Set (Fin n))) →
    edgeCount H > turanEdgeCount n p - 2 * α * (n : ℝ) ^ 2 →
    ∃ H₀ : SimpleGraph (Fin n),
      H₀ ≤ H ∧
      H₀.Colorable p ∧
      edgeCount H₀ > turanEdgeCount n p - 4 * α * (n : ℝ) ^ 2

end Audit.A2878s14
