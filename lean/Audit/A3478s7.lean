import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s7

noncomputable def gaussianExtend (g : ℕ → ℂ) (z : ℤ) : ℂ :=
  if 0 ≤ z then g z.toNat else 0

noncomputable def primeInterval (ε H : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (ε ^ 2 * H) + 1)).filter
    (fun p => Nat.Prime p ∧ ε ^ 2 * H / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * H)

noncomputable def weightedNormalization (x ω : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc (Nat.floor (x / ω)) (Nat.floor x), 1 / (n : ℝ)

noncomputable def correlationMean
    (a H : ℕ) (b h : ℤ) (ε : ℝ) (x ω : ℝ)
    (g₁ g₂ : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Ioc (Nat.floor (x / ω)) (Nat.floor x),
    (∑ p ∈ primeInterval ε H,
      (∑ j ∈ Finset.Icc 1 H,
        if (1 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (H : ℤ) ∧
          (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧
          (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
          (a : ℤ) * (n : ℤ) + (j : ℤ) = (p : ℤ) * b then
          (star (gaussianExtend g₁ p) * star (gaussianExtend g₂ p)) *
            gaussianExtend g₁ ((a : ℤ) * (n : ℤ) + (j : ℤ)) *
            gaussianExtend g₂ ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)
        else 0)) / (n : ℂ)) / (weightedNormalization x ω : ℂ)

def claim_1 : Prop :=
  ∀ (a H Hminus Hplus : ℕ) (b h : ℤ) (ε x ω : ℝ)
    (g₁ g₂ : ℕ → ℂ),
    a ≠ 0 → h ≠ 0 → 0 < ε → x ≥ ω →
      (Hminus : ℝ) ≤ (H : ℝ) → (H : ℝ) ≤ (Hplus : ℝ) →
      (∀ n : ℕ, ‖g₁ n‖ ≤ 1 ∧ ‖g₂ n‖ ≤ 1) →
      (∃ C : ℝ, 0 < C ∧
        C * ε ≤
          ‖(∑ n ∈ Finset.Ioc (Nat.floor (x / ω)) (Nat.floor x),
              (if (a : ℤ) * (n : ℤ) = b then
                gaussianExtend g₁ ((a : ℤ) * (n : ℤ) + b) *
                  gaussianExtend g₂ ((a : ℤ) * (n : ℤ) + b + h)
                else 0) / (n : ℂ)) /
              (weightedNormalization x ω : ℂ)‖) →
      0 < Real.log (H : ℝ) →
      ∃ C : ℝ, 0 < C ∧
        C * ε * (H : ℝ) / Real.log (H : ℝ) ≤
          ‖correlationMean a H b h ε x ω g₁ g₂‖

end Audit.A3478s7
