import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s1

def claim_1 : Prop :=
  ∀ ψ : ℕ → ℝ,
    (∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q) →
    ¬ Summable (fun q : ℕ => ψ q * (Nat.totient q : ℝ) / (q : ℝ)) →
    MeasureTheory.volume
      {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        Set.Infinite
          {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
            abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)}} = 1

end Audit.A2687s1
