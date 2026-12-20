import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8798s2

def claim_1 : Prop := by
  classical
  exact ∀ (P : Set ℕ), (∀ p ∈ P, Nat.Prime p) →
    let inSemigroup : ℕ → Prop := fun n => ∀ p, Nat.Prime p → p ∣ n → p ∈ P
    let partialSum : ℝ → ℝ := fun x =>
      ∑ n ∈ Finset.range (Nat.floor x + 1),
        if inSemigroup n then
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)
        else 0
    let primeReciprocalSum : ℕ → ℝ := fun p =>
      if Nat.Prime p ∧ p ∈ P then 1 / (p : ℝ) else 0
    let eulerProduct : ℝ := ∏' p : ℕ,
      if Nat.Prime p ∧ p ∈ P then 1 - 1 / (p : ℝ) else 1
    Filter.Tendsto partialSum Filter.atTop (nhds eulerProduct) ∧
      (Filter.Tendsto partialSum Filter.atTop (nhds 0) ↔ ¬ Summable primeReciprocalSum)

end Audit.A8798s2
