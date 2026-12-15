import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s6

noncomputable def HasInducedCopy {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ a b, G.Adj (f a) (f b) ↔ H.Adj a b

noncomputable def IsHFree {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ¬ HasInducedCopy H G

noncomputable def IsAnticomplete {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def claim_1 : Prop :=
  ∀ (V : Type*) (H : SimpleGraph V) [Fintype V],
    ∃ δ : ℝ, δ > 0 ∧
      ∀ (W : Type*) (G : SimpleGraph W) [Fintype W],
        IsHFree H G →
        (∀ s : Finset W, G.IsClique s → (s.card : ℝ) < (Fintype.card W : ℝ) ^ δ) →
        ∃ A B : Finset W,
          Disjoint A B ∧
          (Fintype.card W : ℝ) ^ δ ≤ (A.card : ℝ) ∧
          (Fintype.card W : ℝ) ^ δ ≤ (B.card : ℝ) ∧
          IsAnticomplete G A B

end Audit.A3054s6
