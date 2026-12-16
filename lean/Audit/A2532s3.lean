import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s3

noncomputable def paperLogLambda (lam t : ℝ) : ℝ :=
  (Real.rpow t lam - 1) / lam

noncomputable def paperDegenerateDaeheeCoefficient
    (n : ℕ) (lam x : ℝ) : ℝ :=
  iteratedDeriv n
    (fun t : ℝ =>
      if t = 0 then 1
      else paperLogLambda lam (1 + t) / t * (1 + t) ^ x)
    0 / ((n.factorial : ℕ) : ℝ)

noncomputable def paperDegenerateStirlingSecondCoefficient
    (n k : ℕ) (lam : ℝ) : ℝ :=
  iteratedDeriv n
    (fun t : ℝ =>
      (Real.rpow (1 + lam * t) (1 / lam) - 1) ^ k)
    0 / (((n.factorial : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ))

noncomputable def paperDegenerateBernoulliCoefficient
    (n : ℕ) (lam x : ℝ) : ℝ :=
  iteratedDeriv n
    (fun t : ℝ =>
      t / (Real.rpow (1 + lam * t) (1 / lam) - 1) *
        Real.rpow (1 + lam * t) (x / lam))
    0 / ((n.factorial : ℕ) : ℝ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam x : ℝ), lam ≠ 0 →
    paperDegenerateBernoulliCoefficient n lam x =
      ∑ m ∈ Finset.range (n + 1),
        paperDegenerateDaeheeCoefficient m lam x *
          paperDegenerateStirlingSecondCoefficient n m lam

end Audit.A2532s3
