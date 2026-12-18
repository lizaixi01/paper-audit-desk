import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s36

open Finset

noncomputable def copies {h n : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun f : Fin h ↪ Fin n => ∀ a b, H.Adj a b → G.Adj (f a) (f b)).card

def canDelete {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (b : ℝ) : Prop :=
  ∃ Q : SimpleGraph (Fin n), ∃ _ : DecidableRel Q.Adj,
    Q ≤ G ∧ Q.Colorable k ∧ ((G.edgeFinset \ Q.edgeFinset).card : ℝ) ≤ b

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
    (3 : ℕ∞) ≤ H.chromaticNumber →
    ∀ δ : ℝ, 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1) - ε) * (Nat.choose n 2 : ℝ) ≤
            (G.edgeFinset.card : ℝ) →
          (copies H G : ℝ) ≤ ε * (n : ℝ)^h →
          canDelete G (H.chromaticNumber.toNat-1) (δ * (n : ℝ)^2)

end Audit.A3450s36
