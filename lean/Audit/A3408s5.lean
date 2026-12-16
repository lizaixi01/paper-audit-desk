import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s5

noncomputable def OneBounded (f : ℕ → ℂ) : Prop :=
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧
    ∀ n : ℕ, ‖f n‖ ≤ 1

noncomputable def distSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  Real.sqrt (∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * star (g p)).re) / (p : ℝ))

noncomputable def powerChar (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * Complex.log (n : ℂ))

noncomputable def M (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ t : ℝ, |t| ≤ X ∧ y = (distSq f (powerChar t) X) ^ 2}

def IntervalData (X X₀ : ℝ) (P Q : ℕ → ℝ) (η : ℝ) : Prop :=
  0 < X ∧ Real.sqrt X ≤ X₀ ∧ X₀ ≤ X ∧ 0 < η ∧ η < 1 / 6 ∧
  Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) ∧
  (∀ j : ℕ, P j ≤ Q j) ∧
  (∀ j : ℕ, Q j < P (j + 1)) ∧
  (∀ j : ℕ, 2 ≤ j →
    Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)) ∧
  (∀ j : ℕ, 2 ≤ j →
    η / (j : ℝ) ^ 2 * Real.log (P j) ≥
      8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ))

def TypicalFactor (X X₀ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (n : ℕ) : Prop :=
  X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ J →
    ∃ p : ℕ, Nat.Prime p ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j ∧ p ∣ n

def ValidJ (X₀ : ℝ) (Q : ℕ → ℝ) (J : ℕ) : Prop :=
  Q J ≤ Real.exp (Real.sqrt (Real.log X₀)) ∧
  ∀ j : ℕ, Q j ≤ Real.exp (Real.sqrt (Real.log X₀)) → j ≤ J

noncomputable def shortSum (f : ℕ → ℂ) (S : Set ℕ) (h x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1),
    {m : ℕ | x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + h ∧ m ∈ S}.indicator
      (fun m => f m / (h : ℂ)) n

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : ℕ → ℂ), OneBounded f →
      ∀ (η : ℝ), 0 < η → η < 1 / 6 →
        ∃ Xthreshold : ℝ,
          ∀ (X X₀ h : ℝ), Xthreshold < X → 3 ≤ h →
            ∀ (P Q : ℕ → ℝ) (J : ℕ),
              IntervalData X X₀ P Q η →
              ValidJ X₀ Q J →
              1 ≤ P 1 → P 1 ≤ Q 1 → Q 1 ≤ h →
              let S : Set ℕ := {n | TypicalFactor X X₀ P Q J n}
              (1 / X) *
                ∫ x in X..(2 * X), ‖shortSum f S h x‖ ^ 2
              ≤ C * (Real.exp (-M f X) * M f X +
                  (Real.log h) ^ (1 / 3 : ℝ) / (P 1) ^ (1 / 6 - η) +
                  1 / (Real.log X) ^ (1 / 50 : ℝ))

end Audit.A3408s5
