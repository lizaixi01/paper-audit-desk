import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s17

open Matrix

noncomputable def psdSqrt {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.IsHermitian) : Matrix (Fin d) (Fin d) ℂ :=
  (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ)) *
    star (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

noncomputable def fidelity {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.IsHermitian) : ℂ :=
  (Matrix.trace (psdSqrt ρ hρ * σ * psdSqrt ρ hρ)) ^ 2

def claim_1 : Prop :=
  ∀ (d : ℕ) (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (_hρnn : ∀ i, 0 ≤ hρ.eigenvalues i) (_hσnn : ∀ i, 0 ≤ hσ.eigenvalues i)
    (_hρtr : Matrix.trace ρ = 1) (_hσtr : Matrix.trace σ = 1),
    fidelity ρ σ hρ =
      (Matrix.trace (psdSqrt ρ hρ * σ * psdSqrt ρ hρ)) ^ 2

end Audit.A3825s17
