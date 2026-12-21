import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s5

open MeasureTheory

def recurrent (ψ : ℕ → ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ N : ℕ, ∃ q : ℕ, N < q ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ q ∧ Nat.Coprime a q ∧
      (a - ψ q) / (q : ℝ) ≤ x ∧ x ≤ (a + ψ q) / (q : ℝ)}

def claim_1 : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q) →
    (∀ q : ℕ, 1 ≤ q → ψ q = 0 ∨ (1 : ℝ) / 2 ≤ ψ q) →
    ¬ Summable (fun q : ℕ => ψ q * (Nat.totient q : ℝ) / (q : ℝ)) →
    volume (recurrent ψ) = 1

end Audit.A2687s5
