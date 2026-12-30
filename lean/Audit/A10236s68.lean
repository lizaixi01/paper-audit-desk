import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s68

def orthogonalGroup (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  { Q : Matrix (Fin p) (Fin p) ℝ |
    Matrix.transpose Q * Q = 1 ∧ Q * Matrix.transpose Q = 1 }

def grassmannManifold (p n : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  { g : Matrix (Fin p) (Fin p) ℝ | ∃ U ∈ orthogonalGroup p,
    g = Matrix.transpose U *
      Matrix.diagonal (fun i : Fin p => if (i : ℕ) < n then (1 : ℝ) else 0) * U }

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → n < p →
    (∀ Q ∈ orthogonalGroup p, ∀ g ∈ grassmannManifold p n,
      Matrix.transpose Q * g * Q ∈ grassmannManifold p n) ∧
    (∀ g₁ ∈ grassmannManifold p n, ∀ g₂ ∈ grassmannManifold p n,
      ∃ Q ∈ orthogonalGroup p, Matrix.transpose Q * g₁ * Q = g₂)

end Audit.A10236s68
