import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s25

open scoped BigOperators

noncomputable def gammaRatio (m n : ℕ) (lam : Fin m → Fin n → ℝ)
    (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (rho t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + alpha i * t)) *
    (∏ j : Fin n, Real.Gamma (1 + beta j * t))) /
    ((∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ rho)

def completelyMonotonicOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x

def bernsteinOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧ completelyMonotonicOn (deriv f) I

def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : Fin m → Fin n → ℝ)
    (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (rho : ℝ),
    (∀ i j, 0 < lam i j) →
    (∀ i, alpha i = ∑ j : Fin n, lam i j) →
    (∀ j, beta j = ∑ i : Fin m, lam i j) →
    bernsteinOn
      (deriv (fun t : ℝ => Real.log (gammaRatio m n lam alpha beta rho t)))
      (Set.Ioi 0)

end Audit.A3308s25
