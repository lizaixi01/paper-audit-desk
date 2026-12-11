import Mathlib

set_option autoImplicit false

namespace Audit.A1728s1

def permMat {n : Nat} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ j = i then 1 else 0

def claim_1 : Prop :=
  ∀ (n : Nat) (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ),
    (∃ a b : Fin n, a ≠ b ∧ σ = Equiv.swap a b) →
    A.IsSymm →
    (A - permMat σ * A * (permMat σ).transpose).rank = 2 ∧
    (A - permMat σ * A * (permMat σ).transpose).trace = 0

end Audit.A1728s1
