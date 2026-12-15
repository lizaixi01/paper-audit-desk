import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s41

open MeasureTheory Set

noncomputable def alphaFn (m n : ℕ) (lam : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, lam i j

noncomputable def betaFn (m n : ℕ) (lam : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, lam i j

noncomputable def ratioF (m n : ℕ) (lam : Fin m → Fin n → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  ((∏ i, Real.Gamma (1 + alphaFn m n lam i * t)) *
      ∏ j, Real.Gamma (1 + betaFn m n lam j * t)) /
    (∏ i, ∏ j, Real.Gamma (1 + lam i j * t)) ^ rho

def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : Fin m → Fin n → ℝ),
    (∀ i j, 0 < lam i j) →
    ∀ rho : ℝ, rho ≤ 2 →
      ∃ mu : Measure (Set.Ioi (0 : ℝ)),
        ∀ t ∈ Set.Ioi (0 : ℝ),
          iteratedDeriv 2 (fun u => Real.log (ratioF m n lam rho u)) t
            = ∫ s, Real.exp (-(t * (s : ℝ))) ∂mu

end Audit.A3235s41
