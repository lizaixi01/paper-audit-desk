import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s42

noncomputable def CompletelyMonotonicOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ I,
    0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x

noncomputable def GammaRatio
    (m n : ℕ) (lambda : Fin m → Fin n → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + (∑ j : Fin n, lambda i j) * t)) *
    (∏ j : Fin n, Real.Gamma (1 + (∑ i : Fin m, lambda i j) * t))) /
    ((∏ i : Fin m, ∏ j : Fin n,
      Real.Gamma (1 + lambda i j * t)) ^ rho)

noncomputable def GammaRatioLogDerivative
    (m n : ℕ) (lambda : Fin m → Fin n → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => Real.log (GammaRatio m n lambda rho s)) t

noncomputable def BernsteinOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧ CompletelyMonotonicOn I (deriv f)

noncomputable def GammaRatioEndpoint
    (m n : ℕ) (lambda : Fin m → Fin n → ℝ) : ℝ :=
  Real.log
    ((∏ i : Fin m,
      (∑ j : Fin n, lambda i j) ^ (∑ j : Fin n, lambda i j)) *
    (∏ j : Fin n,
      (∑ i : Fin m, lambda i j) ^ (∑ i : Fin m, lambda i j)) /
    ((∏ i : Fin m, ∏ j : Fin n, lambda i j ^ lambda i j) ^ 2))

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (lambda : Fin m → Fin n → ℝ),
    (∀ i j, 0 < lambda i j) →
      BernsteinOn (Set.Ioi 0)
        (GammaRatioLogDerivative m n lambda 2) ∧
      Set.image (GammaRatioLogDerivative m n lambda 2) (Set.Ioi 0)
        = Set.Ioo 0 (GammaRatioEndpoint m n lambda)

end Audit.A3235s42
