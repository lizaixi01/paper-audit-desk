import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s5

noncomputable def logLambda (lam t : ℝ) : ℝ :=
  (Real.rpow (1 + t) lam - 1) / lam

noncomputable def type2DegenFactor (lam t : ℝ) : ℝ :=
  ((1 + t) - (1 + t)⁻¹) / logLambda lam (1 + t)

noncomputable def bStar (n : ℕ) (lam x : ℝ) : ℝ :=
  deriv^[n] (fun t => type2DegenFactor lam t * Real.rpow (1 + t) x) 0

noncomputable def bStarOrder (n k : ℕ) (lam x : ℝ) : ℝ :=
  deriv^[n]
    (fun t => (type2DegenFactor lam t) ^ k * Real.rpow (1 + t) x) 0

def falling (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => x * falling (x - (n : ℝ)) n

def claim_1 : Prop :=
  ∀ (lam : ℝ), lam ≠ 0 →
    ∀ (n : ℕ) (x : ℝ),
      bStar n lam x =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l) * bStar l lam 0 * falling x (n - l) ∧
    ∀ (n k : ℕ) (x : ℝ),
      bStarOrder n k lam x =
        deriv^[n]
          (fun t =>
            (type2DegenFactor lam t) ^ k * Real.rpow (1 + t) x) 0

end Audit.A2527s5
