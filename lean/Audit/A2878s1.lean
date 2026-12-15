import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s1

noncomputable def turanSize (n p : ℕ) : ℕ :=
  ⨆ (f : Fin n → Fin p),
    (Finset.univ.filter (fun e : Sym2 (Fin n) =>
      ∃ x y : Fin n, s(x, y) = e ∧ x ≠ y ∧ f x ≠ f y)).card

def claim_1 : Prop :=
  ∀ (n p : ℕ) (G : SimpleGraph (Fin n)) (t : ℝ),
    1 ≤ p →
    G.CliqueFree (p + 1) →
    0 ≤ t →
    (G.edgeSet.ncard : ℝ) = (turanSize n p : ℝ) - t →
    ∃ H0 : SimpleGraph (Fin n),
      H0 ≤ G ∧ H0.Colorable p ∧ (H0.edgeSet.ncard : ℝ) ≥ (G.edgeSet.ncard : ℝ) - t

end Audit.A2878s1
