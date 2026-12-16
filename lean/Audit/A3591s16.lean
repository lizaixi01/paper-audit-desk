import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3591s16

def IsSignedAdj {α : Type} (A : Matrix α α ℝ) : Prop :=
  (∀ i j, A i j = (-1 : ℝ) ∨ A i j = 0 ∨ A i j = 1) ∧
  (∀ i j, A i j = A j i) ∧
  (∀ i, A i i = 0)

def degreeMatrix {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : Matrix α α ℝ :=
  Matrix.diagonal fun i => ∑ j, |A i j|

def laplacianMatrix {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : Matrix α α ℝ :=
  degreeMatrix A - A

def cartesianProdAdj {ν : ℕ} {n : Fin ν → ℕ}
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix (∀ i, Fin (n i)) (∀ i, Fin (n i)) ℝ :=
  fun u v => ∑ i, if (∀ k, k ≠ i → u k = v k) ∧ u i ≠ v i then A i (u i) (v i) else 0

def kroneckerTerm {ν : ℕ} {n : Fin ν → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (i₀ : Fin ν) :
    Matrix (∀ i, Fin (n i)) (∀ i, Fin (n i)) ℝ :=
  fun u v => ∏ k, if k = i₀ then M k (u k) (v k) else if u k = v k then 1 else 0

def claim_1 : Prop :=
  ∀ (ν : ℕ) (n : Fin ν → ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ),
    (∀ i, IsSignedAdj (A i)) →
    laplacianMatrix (cartesianProdAdj A) =
      ∑ i, kroneckerTerm (fun i => laplacianMatrix (A i)) i ∧
    ∃ (μprod : (∀ i, Fin (n i)) → ℝ) (μ : ∀ i, Fin (n i) → ℝ),
      (∀ u, μprod u = ∑ i, μ i (u i)) ∧
      Matrix.charpoly (laplacianMatrix (cartesianProdAdj A)) =
        ∏ u, (Polynomial.X - Polynomial.C (μprod u)) ∧
      ∀ i, Matrix.charpoly (laplacianMatrix (A i)) =
        ∏ j, (Polynomial.X - Polynomial.C (μ i j))

end Audit.A3591s16
