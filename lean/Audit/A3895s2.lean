import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3895s2

def binaryMatrix (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, B i j = 0 ∨ B i j = 1

def directedAcyclic (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ r : Fin d → ℕ, Function.Injective r ∧
    ∀ i j, B i j = 1 → r i < r j

def spectralRadiusBelowOne (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ μ : ℂ,
    Matrix.det ((μ • (1 : Matrix (Fin d) (Fin d) ℂ)) -
      B.map (fun x : ℝ => (x : ℂ))) = 0 →
    ‖μ‖ < 1

def claim_1 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
    binaryMatrix d B →
    spectralRadiusBelowOne d B →
    (directedAcyclic d B ↔
      Matrix.trace (((1 : Matrix (Fin d) (Fin d) ℝ) - B)⁻¹) = (d : ℝ))

end Audit.A3895s2
