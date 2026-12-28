import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s29

noncomputable def gammaMultinomial (k : ℕ) (top : ℝ) (parts : Fin k → ℝ) : ℝ :=
  Real.Gamma (1 + top) / (∏ r : Fin k, Real.Gamma (1 + parts r))

noncomputable def multivariateBeta (k : ℕ) (a : Fin k → ℝ) : ℝ :=
  (∏ r : Fin k, Real.Gamma (a r)) / Real.Gamma (∑ r : Fin k, a r)

noncomputable def ratioF (m n : ℕ) (lam : Fin m → ℕ → ℝ)
    (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (rho t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + alpha i * t)) *
      (∏ j : Fin n, Real.Gamma (1 + beta j * t))) /
    ((∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j.val * t)) ^ rho)

noncomputable def gammaForm (m n : ℕ) (lam : Fin m → ℕ → ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin m,
    (Real.Gamma (1 + (∑ j : Fin n, lam i j.val * t)) /
      (∏ j : Fin n, Real.Gamma (1 + lam i j.val * t)))) *
  (∏ j : Fin n,
    (Real.Gamma (1 + (∑ i : Fin m, lam i j.val * t)) /
      (∏ i : Fin m, Real.Gamma (1 + lam i j.val * t))))

noncomputable def multinomialForm (m n : ℕ) (lam : Fin m → ℕ → ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin m,
    gammaMultinomial m
      (∑ j : Fin n, lam i j.val * t)
      (fun k : Fin m => lam i k.val * t)) *
  (∏ j : Fin n,
    gammaMultinomial m
      (∑ i : Fin m, lam i j.val * t)
      (fun k : Fin m => lam k j.val * t))

noncomputable def betaForm (m n : ℕ) (lam : Fin m → ℕ → ℝ) (t : ℝ) : ℝ :=
  (1 / (t ^ (2 * m * n - m - n))) *
  (∏ i : Fin m,
    (∑ j : Fin n, lam i j.val) /
      (∏ j : Fin n, lam i j.val)) *
  (1 / (∏ i : Fin m,
    multivariateBeta m (fun k : Fin m => lam i k.val * t))) *
  (∏ j : Fin n,
    (∑ i : Fin m, lam i j.val) /
      (∏ i : Fin m, lam i j.val)) *
  (1 / (∏ j : Fin n,
    multivariateBeta m (fun k : Fin m => lam k j.val * t)))

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (lam : Fin m → ℕ → ℝ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (t : ℝ),
      (∀ i : Fin m, ∀ j : Fin n, 0 < lam i j.val) →
      (∀ i : Fin m, alpha i = (∑ j : Fin n, lam i j.val)) →
      (∀ j : Fin n, beta j = (∑ i : Fin m, lam i j.val)) →
      0 < t →
      (ratioF m n lam alpha beta 2 t = gammaForm m n lam t) ∧
      (gammaForm m n lam t = multinomialForm m n lam t) ∧
      (ratioF m n lam alpha beta 2 t = betaForm m n lam t)

end Audit.A3235s29
