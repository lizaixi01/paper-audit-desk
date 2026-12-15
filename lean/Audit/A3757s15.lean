import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s15

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected →
    ∀ (Δ : ℕ) (w : V),
      G.degree w = Δ →
      (∀ v, G.degree v ≤ Δ) →
      ∀ (lam : ℝ), 0 < lam →
        let V1 : Finset V := G.neighborFinset w
        let V2 : Finset V := Finset.univ.filter (fun v => v ≠ w ∧ ¬G.Adj w v ∧ ∃ u ∈ V1, G.Adj u v)
        let f : V → ℕ := fun v => (G.neighborFinset v).card - ((G.neighborFinset v).filter (fun u => u ∈ V1)).card
        (∏ v ∈ V1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ)))
          + lam * ∏ v ∈ V2, (((f v : ℝ) + 1) * lam + 1) ^ (1 / ((f v : ℝ) + 1))
            / (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))
        ≥ (((Δ : ℝ) + 1) * lam + 1) ^ (1 / ((Δ : ℝ) + 1))
          * ∏ v ∈ V1, ((G.degree v : ℝ) * lam + 1) ^ (1 / (G.degree v : ℝ))

end Audit.A3757s15
