import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s1

noncomputable def logDeg (lam t : ℝ) : ℝ := (1 / lam) * (t ^ lam - 1)

noncomputable def degBern2Gen (lam alpha x t : ℝ) : ℝ :=
  (t / logDeg lam (1 + t)) ^ alpha * (1 + t) ^ x

noncomputable def degBern2 (lam alpha x : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (degBern2Gen lam alpha x) 0

noncomputable def type2DegBern2Gen (lam x t : ℝ) : ℝ :=
  ((1 + t) - (1 + t) ^ (-(1 : ℝ))) / logDeg lam (1 + t) * (1 + t) ^ x

noncomputable def type2DegBern2 (lam x : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (type2DegBern2Gen lam x) 0

noncomputable def type2BernGen (x t : ℝ) : ℝ :=
  t / (Real.exp t - Real.exp (-t)) * Real.exp (x * t)

noncomputable def type2Bern (x : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (type2BernGen x) 0

noncomputable def stirling2 (n k : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => (Real.exp t - 1) ^ k / (Nat.factorial k : ℝ)) 0

noncomputable def claim_1 : Prop :=
  ∀ lam : ℝ, lam ≠ 0 →
    ∀ (x : ℝ) (n : ℕ),
      type2DegBern2 lam x n = degBern2 lam 1 x n + degBern2 lam 1 (x - 1) n ∧
      ∀ r : ℕ, 0 < r →
        ∑ m ∈ Finset.range (n + 1), degBern2 lam (r : ℝ) x m * stirling2 n m
          = ∑ m ∈ Finset.range (n + 1),
              (n.choose m : ℝ) * type2Bern (2 * x / lam - (r : ℝ)) (n - m)
                * lam ^ (n - m)
                * (stirling2 (m + r) r / ((m + r).choose r : ℝ))
                * (2 : ℝ) ^ ((m : ℤ) + (r : ℤ) - (n : ℤ))

end Audit.A2527s1
