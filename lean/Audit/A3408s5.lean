import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s5

open Complex in
noncomputable def distSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ)

noncomputable def mVal (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ⨅ t : {t : ℝ // |t| ≤ X},
    distSq f (fun n => (n : ℂ) ^ ((t.val : ℂ) * Complex.I)) X

noncomputable def typS (X : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun n => ∀ j ∈ Finset.Icc 1 J,
      ∃ p : ℕ, Nat.Prime p ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j ∧ p ∣ n)
    (Classical.decPred _)
    (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 / 6 →
      ∃ Xη : ℝ,
        ∀ (X X₀ h : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
          (∀ n : ℕ, ‖f n‖ ≤ 1) →
          f 1 = 1 →
          (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
          Real.sqrt X ≤ X₀ → X₀ ≤ X →
          (∀ j : ℕ, 1 ≤ j → P j ≤ Q j ∧ Q j < P (j + 1)) →
          Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) →
          (∀ j : ℕ, 2 ≤ j →
            Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)) →
          (∀ j : ℕ, 2 ≤ j →
            η / (j : ℝ) ^ 2 * Real.log (P j) ≥ 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ)) →
          Q J ≤ Real.exp (Real.sqrt (Real.log X₀)) →
          (∀ j : ℕ, J < j → Real.exp (Real.sqrt (Real.log X₀)) < Q j) →
          1 ≤ P 1 → Q 1 ≤ h →
          3 ≤ h → Xη < X →
          (1 / X) * ∫ x in X..2 * X,
            ‖(1 / (h : ℂ)) *
              ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).filter
                (fun n : ℕ => n ∈ typS X P Q J), f n‖ ^ 2
          ≤ C * (Real.exp (- mVal f X) * mVal f X
              + (Real.log h) ^ (1 / 3 : ℝ) / (P 1) ^ (1 / 6 - η : ℝ)
              + 1 / (Real.log X) ^ (1 / 50 : ℝ))

end Audit.A3408s5
