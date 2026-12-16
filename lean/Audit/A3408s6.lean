import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s6

def IsOneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, ‖f n‖ ≤ 1) ∧ f 1 = 1 ∧
    ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → f (m * n) = f m * f n

noncomputable def distSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * star (g p)).re) / (p : ℝ)

noncomputable def pretentiousDist (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  Real.sqrt (distSq f g X)

noncomputable def MgX (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ⨅ t : {t : ℝ // |t| ≤ X},
    (pretentiousDist f (fun n : ℕ => (n : ℂ) ^ (Complex.I * (t : ℝ))) X) ^ 2

def InSset (X : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (n : ℕ) : Prop :=
  X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j

noncomputable def Fsum (f : ℕ → ℂ) (X : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (t : ℝ) : ℂ := by
  classical
  exact ∑ n ∈ (Finset.Iic ⌊2 * X⌋₊).filter (fun n : ℕ => InSset X P Q J n),
    f n / (n : ℂ) ^ (1 + Complex.I * t)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (X X0 η : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
    0 < η → η < 1 / 6 →
    Real.sqrt X ≤ X0 → X0 ≤ X →
    (∀ j : ℕ, 1 ≤ j → P j < Q j) →
    (∀ j : ℕ, 1 ≤ j → Q j < P (j + 1)) →
    Q 1 ≤ Real.exp (Real.sqrt (Real.log X0)) →
    (∀ j : ℕ, 2 ≤ j →
      Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤
        η / (4 * (j : ℝ) ^ 2)) →
    (∀ j : ℕ, 2 ≤ j →
      8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ) ≤
        η / (j : ℝ) ^ 2 * Real.log (P j)) →
    1 ≤ J →
    Q J ≤ Real.exp (Real.sqrt (Real.log X0)) →
    (∀ j : ℕ, J < j →
      ¬ Q j ≤ Real.exp (Real.sqrt (Real.log X0))) →
    IsOneBoundedMultiplicative f →
    ∀ T : ℝ, 1 ≤ T →
      ∫ t in Set.Icc (-T) T, ‖Fsum f X P Q J t‖ ^ 2 ≤
        C * ((T / (X / Q 1) + 1) *
          ((Real.log (Q 1)) ^ ((1 : ℝ) / 3) /
              (P 1) ^ ((1 : ℝ) / 6 - η) +
            MgX f X / Real.exp (MgX f X) +
            1 / (Real.log X) ^ ((1 : ℝ) / 50)))

end Audit.A3408s6
