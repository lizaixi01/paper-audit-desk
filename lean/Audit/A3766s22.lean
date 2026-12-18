import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s22

open scoped Classical

def succCount (n : ℕ) (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ω i = true)).card

def bernoulliMass (p : ℝ) (n : ℕ) (ω : Fin n → Bool) : ℝ :=
  p ^ (succCount n ω) * (1 - p) ^ (n - succCount n ω)

noncomputable def bernoulliSumProbUp (p : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ ω : Fin n → Bool,
    if (succCount n ω : ℝ) / (n : ℝ) ≥ (1 + φ) * p then
      bernoulliMass p n ω
    else
      0

noncomputable def bernoulliSumProbDown (p : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ ω : Fin n → Bool,
    if (succCount n ω : ℝ) / (n : ℝ) ≤ (1 - φ) * p then
      bernoulliMass p n ω
    else
      0

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (p φ : ℝ), 0 ≤ p → p ≤ 1 → 0 < φ → φ ≤ 1 →
      bernoulliSumProbUp p n φ ≤
          Real.exp (-(φ ^ 2 * p * (n : ℝ) / 3)) ∧
        bernoulliSumProbDown p n φ ≤
          Real.exp (-(φ ^ 2 * p * (n : ℝ) / 2))

end Audit.A3766s22
