import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s8

noncomputable def stateProb {S A : Type} [Fintype S] [Fintype A]
    (pol : S → A → ℝ) (trans : S → A → S → ℝ) (d0 : S → ℝ) : ℕ → S → ℝ
  | 0 => d0
  | n + 1 => fun sp => ∑ s, ∑ a, stateProb pol trans d0 n s * pol s a * trans s a sp

noncomputable def rewardAt {S A : Type} [Fintype S] [Fintype A]
    (pol : S → A → ℝ) (trans : S → A → S → ℝ) (rew : S → A → ℝ)
    (d0 : S → ℝ) (n : ℕ) : ℝ :=
  ∑ s, ∑ a, stateProb pol trans d0 n s * pol s a * rew s a

noncomputable def Jval {S A : Type} [Fintype S] [Fintype A]
    (pol : S → A → ℝ) (trans : S → A → S → ℝ) (rew : S → A → ℝ)
    (d0 : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * rewardAt pol trans rew d0 n

noncomputable def discMarg {S A : Type} [Fintype S] [Fintype A]
    (pol : S → A → ℝ) (trans : S → A → S → ℝ) (d0 : S → ℝ)
    (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateProb pol trans d0 n s

noncomputable def empBeh {S A : Type} [Fintype A]
    (cnt : S → A → ℕ) (s : S) (a : A) : ℝ :=
  (cnt s a : ℝ) / (∑ a', (cnt s a' : ℝ))

noncomputable def dcql {S A : Type} [Fintype A]
    (pol : S → A → ℝ) (beh : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, pol s a * (pol s a / beh s a - 1)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (γ Rmax Crδ CTδ δ : ℝ)
    (rew rewHat : S → A → ℝ) (trans transHat : S → A → S → ℝ)
    (pol : S → A → ℝ) (d0 : S → ℝ) (cnt : S → A → ℕ),
    0 < γ → γ < 1 → 0 < δ → δ < 1 → (∀ s a, |rew s a| ≤ Rmax) →
    |Jval pol transHat rewHat d0 γ - Jval pol trans rew d0 γ| ≤
      (Crδ / (1 - γ) + γ * Rmax * CTδ / (1 - γ) ^ 2) *
        ∑ s, discMarg pol transHat d0 γ s *
          (Real.sqrt (Fintype.card A : ℝ) / (∑ a, (cnt s a : ℝ)) *
            Real.sqrt (dcql pol (empBeh cnt) s + 1))

end Audit.A3819s8
