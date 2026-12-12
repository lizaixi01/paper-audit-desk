import Mathlib

set_option autoImplicit false

namespace Audit.A2527s3

noncomputable def logLam (lam t : ℝ) : ℝ :=
  (Real.rpow (1 + t) lam - 1) / lam

noncomputable def eLam (lam y t : ℝ) : ℝ :=
  Real.rpow (1 + lam * t) (y / lam)

noncomputable def bGen (lam : ℝ) (k : ℕ) (x t : ℝ) : ℝ :=
  if t = 0 then (2 : ℝ) ^ k
  else (((1 + t) - (1 + t)⁻¹) / logLam lam t) ^ k * Real.rpow (1 + t) x

noncomputable def betaGen (lam : ℝ) (k : ℕ) (x t : ℝ) : ℝ :=
  if t = 0 then (2 : ℝ) ^ k
  else (((eLam lam 1 t - eLam lam (-1) t) / t) ^ k) * eLam lam x t

noncomputable def s1Gen (lam : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  (logLam lam t) ^ l / (l.factorial : ℝ)

noncomputable def bStarCoeff (lam : ℝ) (k n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (bGen lam k x) 0 / (n.factorial : ℝ)

noncomputable def betaStarNegCoeff (lam : ℝ) (k n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (betaGen lam k x) 0 / (n.factorial : ℝ)

noncomputable def s1Coeff (lam : ℝ) (n l : ℕ) : ℝ :=
  iteratedDeriv n (s1Gen lam l) 0 / (n.factorial : ℝ)

def claim_1 : Prop :=
  ∀ (lam : ℝ), lam ≠ 0 → ∀ (n k : ℕ) (x : ℝ),
    bStarCoeff lam k n x =
      ∑ l ∈ Finset.range (n + 1),
        betaStarNegCoeff lam k l x * s1Coeff lam n l

end Audit.A2527s3
