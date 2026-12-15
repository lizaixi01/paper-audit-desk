import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s25

def CompletelyMonotonicOnSet (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ I, (-1 : ℝ) ^ k * iteratedDeriv k f x ≥ 0

def IsBernsteinOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧ CompletelyMonotonicOnSet (deriv f) I

noncomputable def fRat (m n : ℕ) (lam : Fin m → Fin n → ℝ) (alp : Fin m → ℝ)
    (bet : Fin n → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin m, Real.Gamma (1 + alp i * t)) * (∏ j : Fin n, Real.Gamma (1 + bet j * t)) /
    (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ rho

def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : Fin m → Fin n → ℝ) (alp : Fin m → ℝ) (bet : Fin n → ℝ) (rho : ℝ),
    (∀ i : Fin m, ∀ j : Fin n, 0 < lam i j) →
    (∀ i : Fin m, alp i = ∑ j : Fin n, lam i j) →
    (∀ j : Fin n, bet j = ∑ i : Fin m, lam i j) →
    IsBernsteinOn
      (fun t => deriv (fun s => Real.log (fRat m n lam alp bet rho s)) t)
      (Set.Ioi 0)

end Audit.A3919s25
