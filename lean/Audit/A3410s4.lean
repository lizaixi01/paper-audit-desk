import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s4

def embedComplexToRd (d : ℕ) (z : ℂ) : Fin d → ℝ :=
  fun i => if i.val = 0 then z.re else if i.val = 1 then z.im else 0

def dependsOnRadiusAndFirstAngle (d : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin d → ℝ,
    ‖x‖ = ‖y‖ →
    (∃ c : ℝ, 0 < c ∧ ∀ i : Fin d, i.val < 2 → x i = c * y i) →
    f x = f y

def complexCounterpart (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℂ → ℝ :=
  fun z => f (embedComplexToRd d z)

def claim_1 : Prop :=
  ∀ (d : ℕ), 2 < d →
  ∀ (f : (Fin d → ℝ) → ℝ),
  dependsOnRadiusAndFirstAngle d f →
  (1 / (↑(Real.pi ^ (((d : ℝ) / 2))) : ℂ)) *
      ∫ x : Fin d → ℝ, (f x : ℂ) =
    (1 / ((2 * Complex.I : ℂ) ^ (d - 2 : ℕ) *
      ↑(Real.sqrt Real.pi) *
      ↑(Real.Gamma (((d : ℝ) - 1) / 2)))) *
      ∫ z : ℂ, (complexCounterpart d f z : ℂ) * (z - star z) ^ (d - 2 : ℕ)

end Audit.A3410s4
