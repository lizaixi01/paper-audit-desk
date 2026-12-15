import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3819s6

noncomputable def stepDist {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) (dinit : S → ℝ) : ℕ → S → ℝ
  | 0 => dinit
  | n + 1 => fun s' => ∑ s, ∑ a, stepDist T π dinit n s * π s a * T s a s'

noncomputable def discountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (π : S → A → ℝ) (dinit : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stepDist T π dinit n s

noncomputable def expectedReturn {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (π : S → A → ℝ) (dinit : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, ∑ a, stepDist T π dinit n s * π s a * r s a

noncomputable def dCQL {S A : Type} [Fintype A]
    (π β : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * (π s a / β s a - 1)

noncomputable def empiricalBehavior {S A : Type} [Fintype A]
    (countSA : S → A → ℕ) (s : S) (a : A) : ℝ :=
  (countSA s a : ℝ) / ∑ a', (countSA s a' : ℝ)

noncomputable def zetaValue {S A : Type} [Fintype S] [Fintype A]
    (γ Rmax Crδ CTδ : ℝ)
    (countSA : S → A → ℕ)
    (πstar βhat : S → A → ℝ)
    (That : S → A → S → ℝ) (rhat : S → A → ℝ) (dinit : S → ℝ) : ℝ :=
  2 * (Crδ / (1 - γ) + γ * Rmax * CTδ / (1 - γ) ^ 2) *
      (∑ s, discountedOccupancy That πstar dinit γ s *
        (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (∑ a, (countSA s a : ℝ)) *
          Real.sqrt (dCQL πstar βhat s + 1))) -
    (expectedReturn That rhat πstar dinit γ -
      expectedReturn That rhat βhat dinit γ)

def claim_1 : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A],
    ∀ (γ Rmax δ α Crδ CTδ : ℝ)
      (T : S → A → S → ℝ) (r : S → A → ℝ)
      (That : S → A → S → ℝ) (rhat : S → A → ℝ)
      (dinit : S → ℝ) (πstar βhat : S → A → ℝ)
      (countSA : S → A → ℕ),
      0 < γ → γ < 1 →
      0 < δ → δ < 1 →
      0 < α →
      (∀ s a, |r s a| ≤ Rmax) →
      (∀ s, 0 ≤ dinit s) → (∑ s, dinit s) = 1 →
      (∀ s a, (∀ s', 0 ≤ T s a s') ∧ (∑ s', T s a s') = 1) →
      (∀ s a, (∀ s', 0 ≤ That s a s') ∧ (∑ s', That s a s') = 1) →
      (∀ s a, 0 ≤ πstar s a) → (∀ s, (∑ a, πstar s a) = 1) →
      (∀ s, 0 < ∑ a, (countSA s a : ℝ)) →
      βhat = empiricalBehavior countSA →
      (∀ s a, |rhat s a - r s a| ≤ Crδ / Real.sqrt (countSA s a : ℝ) ∧
        (∑ s', |That s a s' - T s a s'|) ≤ CTδ / Real.sqrt (countSA s a : ℝ)) →
      (∀ π : S → A → ℝ, (∀ s a, 0 ≤ π s a) → (∀ s, (∑ a, π s a) = 1) →
        expectedReturn That rhat π dinit γ -
          α * (1 / (1 - γ)) * (∑ s, discountedOccupancy That π dinit γ s * dCQL π βhat s) ≤
        expectedReturn That rhat πstar dinit γ -
          α * (1 / (1 - γ)) * (∑ s, discountedOccupancy That πstar dinit γ s * dCQL πstar βhat s)) →
      expectedReturn T r πstar dinit γ ≥ expectedReturn T r βhat dinit γ -
        zetaValue γ Rmax Crδ CTδ countSA πstar βhat That rhat dinit ∧
      expectedReturn That rhat πstar dinit γ - expectedReturn That rhat βhat dinit γ ≥
        α * (1 / (1 - γ)) * (∑ s, discountedOccupancy That πstar dinit γ s * dCQL πstar βhat s)

end Audit.A3819s6
