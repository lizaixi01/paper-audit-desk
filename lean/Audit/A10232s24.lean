import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s24

noncomputable def l2NormSq {m : Type} [Fintype m] (v : m → ℝ) : ℝ :=
  ∑ i : m, (v i) ^ 2

def unitNormColumns {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p, Real.sqrt (l2NormSq (fun i => X i j)) = 1

def submatrixCols {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) :
    Matrix (Fin n) {j : Fin p // j ∈ T} ℝ :=
  fun i j => X i j.1

noncomputable def ric {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | ∀ (T : Finset (Fin p)), T.card ≤ S →
    ∀ (c : {j : Fin p // j ∈ T} → ℝ),
      (1 - δ) * l2NormSq c ≤ l2NormSq (Matrix.mulVec (submatrixCols X T) c) ∧
      l2NormSq (Matrix.mulVec (submatrixCols X T) c) ≤ (1 + δ) * l2NormSq c}

def isSparse {p : ℕ} (S : ℕ) (β : Fin p → ℝ) : Prop :=
  ∃ T : Finset (Fin p), T.card ≤ S ∧ ∀ i : Fin p, i ∉ T → β i = 0

def isIdentifiable {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : Prop :=
  ∀ β β' : Fin p → ℝ, isSparse S β → isSparse S β' →
    Matrix.mulVec X β = Matrix.mulVec X β' → β = β'

def claim_1 : Prop :=
  ∀ (n p S : ℕ), 0 < n → 0 < p → 0 < S → 2 * S ≤ p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ), unitNormColumns X →
      isIdentifiable X S → ric X (2 * S) < 1

end Audit.A10232s24
