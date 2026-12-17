import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s10

def isMoorePenrose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ Matrix.transpose (A * B) = A * B ∧ Matrix.transpose (B * A) = B * A

noncomputable def moorePenrose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Classical.epsilon (isMoorePenrose A)

def isSymmIrredLooplessLaplacian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose L = L ∧
  (∀ i j : Fin n, i ≠ j → L i j ≤ 0) ∧
  (∀ i : Fin n, Finset.univ.sum (fun j : Fin n => L i j) = 0) ∧
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, L i j ≠ 0)

def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ => 1)

def stdBasis (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  fun k => if k = i then 1 else 0

def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (Matrix.mulVec M v)

noncomputable def effectiveResistance {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  quadForm (moorePenrose L) (stdBasis n i - stdBasis n j)

def dirichletLaplacian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of (fun i j => L (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j))

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (L : Matrix (Fin n) (Fin n) ℝ), isSymmIrredLooplessLaplacian L →
    (∀ (δ : ℝ), δ ≠ 0 →
      (L + (δ / (n : ℝ)) • allOnesMatrix n).det ≠ 0 ∧
      (L + (δ / (n : ℝ)) • allOnesMatrix n)⁻¹ =
        moorePenrose L + (1 / (δ * (n : ℝ))) • allOnesMatrix n) ∧
    (∀ (δ : ℝ), δ ≠ 0 → ∀ (i j : Fin n),
      effectiveResistance L i j =
        quadForm (moorePenrose L) (stdBasis n i - stdBasis n j) ∧
      quadForm (moorePenrose L) (stdBasis n i - stdBasis n j) =
        quadForm (L + (δ / (n : ℝ)) • allOnesMatrix n)⁻¹ (stdBasis n i - stdBasis n j)) ∧
    (3 ≤ n →
      (dirichletLaplacian L).det ≠ 0 ∧
      ∀ (i j : Fin (n - 1)),
        effectiveResistance L (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j) =
          quadForm (moorePenrose L)
            (stdBasis n (Fin.castLE (Nat.sub_le n 1) i) -
              stdBasis n (Fin.castLE (Nat.sub_le n 1) j)) ∧
        quadForm (moorePenrose L)
            (stdBasis n (Fin.castLE (Nat.sub_le n 1) i) -
              stdBasis n (Fin.castLE (Nat.sub_le n 1) j)) =
          quadForm (dirichletLaplacian L)⁻¹ (stdBasis (n - 1) i - stdBasis (n - 1) j))

end Audit.A3629s10
