import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s4

open MeasureTheory Complex Real

noncomputable def axialCoord {d : ℕ} (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  let x0 := x ⟨0,lt_of_lt_of_le (Nat.zero_lt_succ 2) hd⟩
  Complex.mk x0 (Real.sqrt (‖x‖^2-x0^2))

def counterpart {d : ℕ} (hd : 3 ≤ d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : ℂ → ℝ) : Prop :=
  (∀ x, f x=F (axialCoord hd x)) ∧ (∀ z, F (star z)=F z)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : ℂ → ℝ),
    counterpart hd f F → Integrable f →
    (1/((2*Complex.I)^(d-2)*(Real.sqrt Real.pi : ℂ)*(Real.Gamma (((d:ℝ)-1)/2) : ℂ))) *
      (∫ z : ℂ, (F z : ℂ)*(z-star z)^(d-2)) =
      (((1/Real.pi^((d : ℝ)/2))*(∫ x : EuclideanSpace ℝ (Fin d), f x) : ℝ) : ℂ)

end Audit.A3410s4
