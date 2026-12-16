import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s15

noncomputable def alphaVec (m n : ℕ) (lam : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, lam i j

noncomputable def betaVec (m n : ℕ) (lam : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, lam i j

noncomputable def fRatio (m n : ℕ) (lam : Fin m → Fin n → ℝ) (ρ : ℝ) : ℝ → ℝ :=
  fun t =>
    ((∏ i : Fin m, Real.Gamma (1 + alphaVec m n lam i * t)) *
      (∏ j : Fin n, Real.Gamma (1 + betaVec m n lam j * t))) /
      (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ ρ

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (lam : Fin m → Fin n → ℝ), (∀ i j, 0 < lam i j) →
      StrictMonoOn (fRatio m n lam 2) (Set.Ioi (0 : ℝ)) ∧
      ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t => Real.log (fRatio m n lam 2 t)) ∧
      fRatio m n lam 2 '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ)

end Audit.A3308s15
