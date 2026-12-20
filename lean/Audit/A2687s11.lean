import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s11

def tauK : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, 0 => 0
  | k + 1, n => (Nat.divisors n).sum (fun d => tauK k (n / d))

def IsMultiplicativeOnPositive (f : ℕ → ℝ) : Prop :=
  f 1 = 1 ∧
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
    f (m * n) = f m * f n

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, 0 < C ∧
      ∀ f : ℕ → ℝ,
        IsMultiplicativeOnPositive f →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ (tauK k n : ℝ)) →
        ∀ x : ℝ, 1 ≤ x →
          abs ((Finset.Icc 1 (Nat.floor x)).sum (fun n => f n)) ≤
            C * (x * Real.exp
              ((Finset.filter Nat.Prime (Finset.Icc 2 (Nat.floor x))).sum
                (fun p => (f p - 1) / (p : ℝ))))

end Audit.A2687s11
