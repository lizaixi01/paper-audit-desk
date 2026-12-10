import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option autoImplicit false

namespace Audit.A1759

open scoped Kronecker

def isComplexHadamard {I : Type} [Fintype I] [DecidableEq I] (h : Matrix I I ℂ) : Prop :=
  (∀ i j, ‖h i j‖ = 1) ∧ h * h.conjTranspose = (Fintype.card I : Matrix I I ℂ)

def diagonalizes {I : Type} [Fintype I] [DecidableEq I] (h a : Matrix I I ℂ) : Prop :=
  ∃ d : I → ℂ, a*h = h*Matrix.diagonal d

def claim_1 : Prop :=
  ∀ (n m : Nat) (a h : Matrix (Fin n) (Fin n) ℂ) (b k : Matrix (Fin m) (Fin m) ℂ),
    0 < n → 0 < m → isComplexHadamard h → isComplexHadamard k →
    diagonalizes h a → diagonalizes k b →
      isComplexHadamard (h ⊗ₖ k) ∧
      diagonalizes (h ⊗ₖ k) (a ⊗ₖ b) ∧
      diagonalizes (h ⊗ₖ k) (a ⊗ₖ 1 + 1 ⊗ₖ b)

end Audit.A1759
