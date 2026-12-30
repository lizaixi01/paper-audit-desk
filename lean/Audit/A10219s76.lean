import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s76

def dotProductVec {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def isOrthonormal {n : ℕ} (u : Fin n → Fin n → ℝ) : Prop :=
  ∀ k l : Fin n, dotProductVec (u k) (u l) = (if k = l then 1 else 0)

def outerProd {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun (i j : Fin n) => x i * y j)

def isFullRankSVD {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (σ : Fin n → ℝ) (u v : Fin n → Fin n → ℝ),
    isOrthonormal u ∧
    isOrthonormal v ∧
    (∀ i j : Fin n, i ≤ j → σ j ≤ σ i) ∧
    (∀ k : Fin n, 0 ≤ σ k) ∧
    (∀ k : Fin n, σ k ≠ 0) ∧
    M = ∑ k : Fin n, σ k • outerProd (u k) (v k)

def samplingOp {n : ℕ} (Ω : Finset (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : {p : Fin n × Fin n // p ∈ Ω} → ℝ :=
  fun p => X p.1.1 p.1.2

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (M : Matrix (Fin n) (Fin n) ℝ), isFullRankSVD M →
      ∀ (Ω : Finset (Fin n × Fin n)), Ω ≠ Finset.univ →
        ∃ (M' : Matrix (Fin n) (Fin n) ℝ),
          isFullRankSVD M' ∧ M' ≠ M ∧ samplingOp Ω M' = samplingOp Ω M

end Audit.A10219s76
