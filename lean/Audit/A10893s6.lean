import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10893s6

noncomputable def poissonWeight (lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ n / (Nat.factorial n : ℝ)

noncomputable def poissonExp (lam : ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, poissonWeight lam n * h n

noncomputable def poissonProb (lam : ℝ) (s : Set ℕ) : ℝ :=
  ∑' n : ℕ, Set.indicator s (poissonWeight lam) n

noncomputable def f (x : ℝ) : ℝ :=
  (1 + x) * Real.log (1 + x) - x

noncomputable def g (x : ℝ) : ℝ :=
  if (1 : ℝ) ≤ x then x * Real.log x - x + 1 else 0

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam →
    (∀ theta : ℝ,
      poissonExp lam (fun n : ℕ => Real.exp (theta * (n : ℝ))) =
        Real.exp (lam * (Real.exp theta - 1))) ∧
    (∀ theta : ℝ, 0 < theta →
      poissonExp lam (fun n : ℕ => Real.exp (theta * |(n : ℝ) - lam|)) ≤
        2 * Real.exp (lam * (Real.exp theta - 1 - theta))) ∧
    (∀ x : ℝ, 0 < x →
      poissonProb lam {n : ℕ | lam * x < (n : ℝ)} ≤
        Real.exp (-lam * g x)) ∧
    (∀ x : ℝ, 0 < x →
      poissonProb lam {n : ℕ | lam * x < |(n : ℝ) - lam|} ≤
        2 * Real.exp (-lam * f x)) ∧
    (∀ x : ℝ, 0 < x →
      poissonProb lam {n : ℕ | lam * x < (n : ℝ)} ≤ lam)

end Audit.A10893s6
