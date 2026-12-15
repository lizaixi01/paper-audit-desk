import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s6

open MeasureTheory BigOperators Set

/-- Multiplicative in the paper sense. -/
def MultC (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n

/-- Squared distance to n^{it} summed over primes at most X. -/
noncomputable def dSq (f : ℕ → ℂ) (t : ℝ) (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
    (1 - (f p * ((p : ℂ) ^ (t * Complex.I))).re) / (p : ℝ)

/-- M(f;X) defined as infimum over t with |t| ≤ X of the squared distance. -/
noncomputable def Mfin (f : ℕ → ℂ) (X : ℕ) : ℝ :=
  ⨅ t ∈ {t : ℝ | |t| ≤ (X : ℝ)}, dSq f t X

/-- The set S of integers between X and 2X having at least one prime factor in each interval [P_j, Q_j] with Q_j ≤ exp(sqrt(log X₀)). -/
def Sset (X : ℕ) (X₀ : ℝ) (P Q : ℕ → ℝ) : Set ℕ :=
  {n | X ≤ n ∧ n ≤ 2 * X ∧
      ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X₀)) →
        ∃ p : ℕ, Nat.Prime p ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j ∧ p ∣ n}

/-- F(s) as the sum over n in S with X ≤ n ≤ 2X of f(n)/n^s, using the indicator of S to avoid a decidability requirement. -/
noncomputable def Fser (f : ℕ → ℂ) (X : ℕ) (S : Set ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc X (2 * X), S.indicator (fun n => f n / (n : ℂ) ^ s) n

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℕ → ℂ) (X : ℕ) (X₀ : ℝ) (η : ℝ) (P Q : ℕ → ℝ) (T : ℝ),
      MultC f →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      1 ≤ X →
      Real.sqrt (X : ℝ) ≤ X₀ ∧ (X : ℝ) ≤ X₀ →
      0 < η ∧ η < 1 / 6 →
      1 ≤ T →
      Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) →
      (∀ j : ℕ, 2 ≤ j →
        Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)) →
      (∀ j : ℕ, 2 ≤ j →
        (η / (j : ℝ) ^ 2) * Real.log (P j) ≥ 8 * Real.log (Q (j - 1)) + 16 * Real.log j) →
      ∫ t in Set.Icc (-T) T,
          ‖Fser f X (Sset X X₀ P Q) (1 + Complex.I * t)‖ ^ 2 ∂volume ≤
        C * (T / ((X : ℝ) / Q 1) + 1) *
          (Real.rpow (Real.log (Q 1)) (1 / 3) / Real.rpow (P 1) (1 / 6 - η)
            + Mfin f X / Real.exp (Mfin f X)
            + 1 / Real.rpow (Real.log (X : ℝ)) (1 / 50))

end Audit.A3408s6
