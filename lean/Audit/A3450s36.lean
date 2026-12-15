import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s36

noncomputable def vH {V : Type} [Fintype V] (H : SimpleGraph V) : ℕ := Fintype.card V

noncomputable def chromNum {V : Type} [Fintype V] (H : SimpleGraph V) : ℕ :=
  H.chromaticNumber.toNat

noncomputable def numCopies {V W : Type} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Set.ncard {K : SimpleGraph W | K ≤ G ∧ Nonempty (SimpleGraph.Iso H K)}

noncomputable def numEdges {W : Type} [Fintype W] (G : SimpleGraph W) : ℕ :=
  G.edgeSet.ncard

def claim_1 : Prop :=
  ∀ (δ : ℝ), 0 < δ →
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 3 ≤ chromNum H →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          (numCopies H G : ℝ) ≤ ε * (n : ℝ) ^ (vH H) →
          (1 - 1 / ((chromNum H : ℝ) - 1) - ε) * (Nat.choose n 2 : ℝ) ≤ (numEdges G : ℝ) →
          ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧
            G'.Colorable (chromNum H - 1) ∧
            ((numEdges G : ℝ) - (numEdges G' : ℝ)) ≤ δ * (n : ℝ) ^ 2

end Audit.A3450s36
