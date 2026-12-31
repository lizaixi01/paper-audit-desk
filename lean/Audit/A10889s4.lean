import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10889s4

noncomputable def modeCount (fc : ℕ) : ℕ := 2 * fc + 1

noncomputable def l1Norm {N : ℕ} (v : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, ‖v i‖

noncomputable def coordProjection {N : ℕ} (T : Finset (Fin N)) (v : Fin N → ℂ) :
    Fin N → ℂ :=
  fun i => if i ∈ T then v i else 0

noncomputable def complementSupport {N : ℕ} (T : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ T

noncomputable def partialFourier (N fc : ℕ) (v : Fin N → ℂ) :
    Fin (modeCount fc) → ℂ :=
  fun j => ∑ t : Fin N,
    v t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      (((j : ℕ) : ℂ) - (fc : ℂ)) *
        (((t : ℕ) : ℂ) / (N : ℂ))))

noncomputable def srf (N fc : ℕ) : ℝ :=
  (N : ℝ) / (modeCount fc : ℝ)

noncomputable def isSupport {N : ℕ} (x : Fin N → ℂ) (T : Finset (Fin N)) : Prop :=
  ∀ i : Fin N, i ∈ T ↔ x i ≠ 0

noncomputable def torusGridDist (N : ℕ) (i j : Fin N) : ℝ :=
  let d : ℝ :=
    |(((i : ℕ) : ℝ) / (N : ℝ)) -
      (((j : ℕ) : ℝ) / (N : ℝ))|
  min d (1 - d)

noncomputable def separationCondition (N fc : ℕ) (T : Finset (Fin N)) : Prop :=
  ∀ i : Fin N, i ∈ T → ∀ j : Fin N, j ∈ T → i ≠ j →
    (2 : ℝ) / (fc : ℝ) ≤ torusGridDist N i j

noncomputable def hasNullspaceBound (N fc : ℕ) (T : Finset (Fin N)) (rho : ℝ) : Prop :=
  ∀ h : Fin N → ℂ, partialFourier N fc h = 0 →
    l1Norm (coordProjection T h) ≤
      rho * l1Norm (coordProjection (complementSupport T) h)

def claim_1 : Prop :=
  ∀ (N fc : ℕ) (x : Fin N → ℂ) (T : Finset (Fin N)),
    0 < N →
    0 < fc →
    isSupport x T →
    separationCondition N fc T →
    (∃ rho alpha : ℝ,
      0 < rho ∧ rho < 1 ∧ 0 < alpha ∧
      1 - rho = alpha / (srf N fc) ^ 2 ∧
      hasNullspaceBound N fc T rho) ∧
    ((3.03 : ℝ) ≤ srf N fc →
      ∃ rho : ℝ,
        0 < rho ∧ rho < 1 ∧
        1 - rho = (0.0883 : ℝ) / (srf N fc) ^ 2 ∧
        hasNullspaceBound N fc T rho)

end Audit.A10889s4
