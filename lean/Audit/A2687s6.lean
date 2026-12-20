import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s6

open scoped Classical

noncomputable def paperA (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩
    ⋃ a ∈ ({a : ℕ | 1 ≤ a ∧ a ≤ q ∧ Nat.gcd a q = 1} : Set ℕ),
      Set.Icc (((a : ℝ) - ψ q) / (q : ℝ))
        (((a : ℝ) + ψ q) / (q : ℝ))

noncomputable def paperLambda (s : Set ℝ) : ℝ :=
  (MeasureTheory.volume s).toReal

noncomputable def paperM (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  max ((r : ℝ) * ψ q) ((q : ℝ) * ψ r)

noncomputable def paperProduct (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (Nat.divisors ((q * r) / ((Nat.gcd q r) ^ 2))).prod (fun p =>
    if Nat.Prime p ∧
        paperM ψ q r / (Nat.gcd q r : ℝ) < (p : ℝ)
    then (1 : ℝ) + (1 : ℝ) / (p : ℝ)
    else 1)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (ψ : ℕ → ℝ) (q r : ℕ),
      1 ≤ q → 1 ≤ r → q ≠ r →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ ψ n ∧ ψ n ≤ (1 : ℝ) / 2) →
      paperLambda (paperA ψ q ∩ paperA ψ r) /
          (paperLambda (paperA ψ q) * paperLambda (paperA ψ r))
        ≤ C *
          ((if (Nat.gcd q r : ℝ) ≤ paperM ψ q r
            then (1 : ℝ) else 0) *
            paperProduct ψ q r)

end Audit.A2687s6
