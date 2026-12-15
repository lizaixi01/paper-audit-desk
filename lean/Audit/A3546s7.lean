import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s7

def posSpace (N : ℕ) : Set (Fin N → ℝ) :=
  { y | ∀ i, 0 < y i }

noncomputable def whitMeas (N : ℕ) : MeasureTheory.Measure (Fin N → ℝ) :=
  (MeasureTheory.volume.restrict (posSpace N)).withDensity
    (fun y => ∏ i, ENNReal.ofReal ((y i)⁻¹))

def claim_1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (thetaHat : ℕ → ℝ) (theta : Fin N → ℝ),
    (∀ (k : ℕ) (j : Fin N), 0 < thetaHat (k + 1) + theta j) →
    (∀ (k : ℕ) (j : Fin N), theta j - thetaHat (k + 1) < 0 ∧ 0 < thetaHat (k + 1)) →
    ∀ (Psi : (Fin N → ℝ) → ℂ) (muDens : (Fin N → ℝ) → (Fin N → ℝ) → ℂ),
      ∀ (y0 : Fin N → ℝ), (∀ i, 0 < y0 i) →
        ∀ n : ℕ, 1 ≤ n →
          MeasureTheory.MemLp
            (fun y => muDens y0 y / Psi y * ∏ i, (y i : ℂ))
            2
            (whitMeas N)

end Audit.A3546s7
