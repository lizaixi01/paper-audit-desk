import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s5

def HasInducedCopy {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W → V) : Prop :=
  Function.Injective f ∧ ∀ w₁ w₂, G.Adj (f w₁) (f w₂) ↔ H.Adj w₁ w₂

def InducedCopyFree {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ ∃ f : W → V, HasInducedCopy G H f

def CompleteTo {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

def AnticompleteTo {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def claim_1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), InducedCopyFree G H →
        ∃ A B : Finset V, Disjoint A B ∧
          (Fintype.card V : ℝ) ^ δ ≤ (A.card : ℝ) ∧
          (Fintype.card V : ℝ) ^ δ ≤ (B.card : ℝ) ∧
          (CompleteTo G A B ∨ AnticompleteTo G A B)

end Audit.A3054s5
