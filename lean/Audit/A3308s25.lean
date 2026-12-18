import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s25

noncomputable def completelyMonotonicOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x

noncomputable def bernsteinOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧ completelyMonotonicOn (deriv f) I

noncomputable def alphaVec (m n : ℕ) (lam : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, lam i j

noncomputable def betaVec (m n : ℕ) (lam : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, lam i j

noncomputable def fRatio (m n : ℕ) (lam : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + alphaVec m n lam i * t)) *
    (∏ j : Fin n, Real.Gamma (1 + betaVec m n lam j * t))) /
    (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ ρ

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (lam : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 < lam i j) →
    ∀ ρ : ℝ,
      bernsteinOn (deriv (fun t => Real.log (fRatio m n lam ρ t))) (Set.Ioi (0 : ℝ))

end Audit.A3308s25
