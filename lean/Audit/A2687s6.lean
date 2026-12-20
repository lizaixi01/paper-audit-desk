import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s6

noncomputable def CAq (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  Set.Icc (0 : ℝ) (1 : ℝ) ∩
    {x : ℝ | ∃ a : ℕ,
      1 ≤ a ∧ a ≤ q ∧ Nat.gcd a q = 1 ∧
      ((a : ℝ) - ψ q) / (q : ℝ) ≤ x ∧
      x ≤ ((a : ℝ) + ψ q) / (q : ℝ)}

noncomputable def lam (S : Set ℝ) : ℝ :=
  ENNReal.toReal (MeasureTheory.volume S)

noncomputable def Mq (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  max ((r : ℝ) * ψ q) ((q : ℝ) * ψ r)

noncomputable def primeProduct (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  Finset.prod
    (Finset.filter
      (fun p : ℕ =>
        Nat.Prime p ∧
        (p : ℝ) > Mq ψ q r / (Nat.gcd q r : ℝ))
      (Nat.divisors (q * r / ((Nat.gcd q r) ^ 2))))
    (fun p : ℕ => (1 : ℝ) + (1 : ℝ) / (p : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ (ψ : ℕ → ℝ),
    (∀ n : ℕ, 0 < n → 0 ≤ ψ n ∧ ψ n ≤ (1 / 2 : ℝ)) →
    ∃ C : ℝ,
      0 < C ∧
      ∀ q r : ℕ,
        0 < q → 0 < r → q ≠ r →
        |(lam (CAq ψ q ∩ CAq ψ r) /
            (lam (CAq ψ q) * lam (CAq ψ r)))| ≤
          C * ((if (Nat.gcd q r : ℝ) ≤ Mq ψ q r
                then (1 : ℝ)
                else 0) *
               primeProduct ψ q r)

end Audit.A2687s6
