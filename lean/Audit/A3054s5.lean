import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s5

universe u v

def HasInducedCopy {V : Type u} {W : Type v} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ s : Set W, Nonempty (H ≃g G.induce s)

def claim_1 : Prop :=
  ∀ (V : Type u) [Fintype V] (H : SimpleGraph V),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Type v) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
        ¬ HasInducedCopy H G →
        ∃ A B : Finset W, Disjoint A B ∧
          (Fintype.card W : ℝ) ^ δ ≤ (A.card : ℝ) ∧
          (Fintype.card W : ℝ) ^ δ ≤ (B.card : ℝ) ∧
          ((∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b))

end Audit.A3054s5
