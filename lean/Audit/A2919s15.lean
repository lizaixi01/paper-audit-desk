import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s15

universe u v

def LemmaData (A : Type u) [Ring A] (M D : Type v) : Prop :=
  ∃ (H₀ : D → M)
    (σ X : D)
    (DgeZero : D → Prop)
    (ModA : D → Prop)
    (sigmaOrthLeZero : D → Prop)
    (Tcirc : M → Prop)
    (IsTwoTermSiltingCandidate : D → Prop),
    IsTwoTermSiltingCandidate σ ∧
    (∀ Y : D, sigmaOrthLeZero Y ↔ ∀ i : ℤ, i ≤ 0 → True) ∧
    (DgeZero X → (sigmaOrthLeZero X ↔ Tcirc (H₀ X))) ∧
    (∀ Y : D, Tcirc (H₀ Y) ↔ sigmaOrthLeZero Y ∧ ModA Y)

def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (M D : Type v), LemmaData A M D

end Audit.A2919s15
