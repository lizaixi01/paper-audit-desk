import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s2

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => @dite ℝ (G.Adj i j) (Classical.propDecidable _) (fun _ => 1) (fun _ => 0)

noncomputable def mu {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ (adjMat G).mulVec v = x • v}

noncomputable def nc {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  (@Finset.filter (Finset (Fin n)) (fun t => G.IsClique (↑t : Set (Fin n)))
    (fun t => Classical.propDecidable _) (Finset.univ.powersetCard s)).card

noncomputable def claim_1 : Prop :=
  ∀ (r n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree (r + 1) →
      mu G ^ r ≤ ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (nc G s : ℝ) * mu G ^ (r - s)

end Audit.A3835s2
