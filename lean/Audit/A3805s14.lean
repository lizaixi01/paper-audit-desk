import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s14

noncomputable def indPoly {β : Type} [Fintype β] (H : SimpleGraph β) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I : Finset β, if (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ H.Adj u v) then lam ^ I.card else 0

noncomputable def distFinset {α : Type} [Fintype α] (G : SimpleGraph α) (w : α) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def distFinsetGe {α : Type} [Fintype α] (G : SimpleGraph α) (w : α) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun v => k ≤ G.dist w v)

noncomputable def fval {α : Type} [DecidableEq α] [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (w v : α) : ℕ :=
  (G.neighborFinset v \ G.neighborFinset w).card

noncomputable def eval_ {α : Type} [DecidableEq α] [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (w v : α) : ℕ :=
  (G.neighborFinset v ∩ G.neighborFinset w).card

def claim_1 : Prop :=
  ∀ {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (w : α) (Delta : ℕ) (lam : ℝ),
    0 < lam →
    G.Connected →
    G.degree w = Delta →
    (∀ v, G.degree v ≤ Delta) →
    (∀ u ∈ distFinset G w 2, eval_ G w u + fval G w u = G.degree u) →
    lam * indPoly (G.induce {v | v ≠ w ∧ ¬ G.Adj w v}) lam =
      lam *
        (∏ v ∈ distFinset G w 2,
          (((fval G w v : ℝ) + 1) * lam + 1) ^ (1 / ((fval G w v : ℝ) + 1))) *
        (∏ v ∈ distFinsetGe G w 3,
          (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)))

end Audit.A3805s14
