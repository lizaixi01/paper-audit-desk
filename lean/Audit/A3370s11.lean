import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s11

noncomputable def dFourier (N : ℕ) (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, f t *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def sgnVec (N : ℕ) (f : Fin N → ℂ) (t : Fin N) : ℂ :=
  if f t = 0 then 0 else f t / (‖f t‖ : ℂ)

noncomputable def ell1 (N : ℕ) (g : Fin N → ℂ) : ℝ :=
  ∑ t : Fin N, ‖g t‖

def FminorInjective (N : ℕ) (T : Set (Fin N)) (Ω : Set (Fin N)) : Prop :=
  ∀ g : Fin N → ℂ, (∀ t, t ∉ T → g t = 0) →
    (∀ k ∈ Ω, dFourier N g k = 0) → ∀ t, g t = 0

def IsUniqueMinimizer (N : ℕ) (Ω : Set (Fin N)) (f : Fin N → ℂ) : Prop :=
  ∀ g : Fin N → ℂ, (∀ k ∈ Ω, dFourier N g k = dFourier N f k) →
    ell1 N g ≤ ell1 N f → g = f

def HasDualCert (N : ℕ) (Ω : Set (Fin N)) (f : Fin N → ℂ) : Prop :=
  ∃ P : Fin N → ℂ,
    (∀ k, k ∉ Ω → dFourier N P k = 0) ∧
    (∀ t ∈ Function.support f, P t = sgnVec N f t) ∧
    (∀ t, t ∉ Function.support f → ‖P t‖ < 1)

def claim_1 : Prop :=
  ∀ (N : ℕ) (Ω : Set (Fin N)) (f : Fin N → ℂ),
    (HasDualCert N Ω f →
      FminorInjective N (Function.support f) Ω →
      IsUniqueMinimizer N Ω f) ∧
    (IsUniqueMinimizer N Ω f → HasDualCert N Ω f)

end Audit.A3370s11
