import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s5

def inDiscreteUnitBall (d : ℕ) (Δ : ℝ) (x : Fin d → ℝ) : Prop :=
  (∃ z : Fin d → ℤ, ∀ i, x i = Δ / Real.sqrt (d : ℝ) * (z i : ℝ)) ∧
    ∑ i, x i ^ 2 ≤ 1

def inUnitBall (d : ℕ) (x : Fin d → ℝ) : Prop :=
  ∑ i, x i ^ 2 ≤ 1

def bilinearForm (m n : ℕ) (R : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * R i j * y j

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < n → n ≤ m →
  ∀ (Δ : ℝ) (R : Fin m → Fin n → ℝ) (B : ℝ),
    (∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
      inDiscreteUnitBall m Δ x →
      inDiscreteUnitBall n Δ y →
      |bilinearForm m n R x y| ≤ B) →
    (∀ (x' : Fin m → ℝ) (y' : Fin n → ℝ),
      inUnitBall m x' →
      inUnitBall n y' →
      |bilinearForm m n R x' y'| ≤ ((1 - Δ) ^ 2)⁻¹ * B)

end Audit.A10903s5
