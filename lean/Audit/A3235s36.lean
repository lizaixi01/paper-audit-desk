import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s36

noncomputable def Bvec {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∏ x : Fin k, Real.Gamma (a x)) / Real.Gamma (∑ x : Fin k, a x)

noncomputable def fRat (m n : ℕ) (lam : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin m, Real.Gamma (1 + (∑ j : Fin n, lam i j) * t)) *
    (∏ j : Fin n, Real.Gamma (1 + (∑ i : Fin m, lam i j) * t)) /
  (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ 2

noncomputable def rhsRat (m n : ℕ) (lam : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  (t ^ (2 * m * n - m - n))⁻¹ *
    (∏ i : Fin m, (∑ j : Fin n, lam i j) / ∏ j : Fin n, lam i j) *
    (1 / ∏ i : Fin m, Bvec (fun j : Fin m => lam i j * t)) *
    (∏ j : Fin n, (∑ i : Fin m, lam i j) / ∏ i : Fin m, lam i j) *
    (1 / ∏ j : Fin n, Bvec (fun i : Fin m => lam i j * t))

def claim_1 : Prop :=
  ∀ m n : ℕ, ∀ lam : ℕ → ℕ → ℝ,
    (∀ i j : ℕ, i < m → j < n → 0 < lam i j) →
    ∀ t : ℝ, 0 < t → fRat m n lam t = rhsRat m n lam t

end Audit.A3235s36
