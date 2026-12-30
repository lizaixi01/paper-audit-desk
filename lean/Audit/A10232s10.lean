import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s10

noncomputable def l2NormSq {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sum (fun i => (v i) ^ 2)

noncomputable def l2Norm {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

def col {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) : Fin n → ℝ :=
  fun j => X j i

def submatrixCols {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) :
    Matrix (Fin n) ↥T ℝ :=
  fun i j => X i j.1

noncomputable def restrictedIsometryConst {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {d : ℝ | ∀ (T : Finset (Fin p)), T.card ≤ S → ∀ (c : ↥T → ℝ),
    (1 - d) * l2NormSq c ≤ l2NormSq (Matrix.mulVec (submatrixCols X T) c) ∧
    l2NormSq (Matrix.mulVec (submatrixCols X T) c) ≤ (1 + d) * l2NormSq c}

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      (∀ i : Fin p, l2Norm (col X i) < Real.sqrt (1 + restrictedIsometryConst X 1)) ∧
      (∀ (y : Fin n → ℝ) (betaTilde : Fin p → ℝ) (lam_p σ : ℝ),
        0 < lam_p → 0 ≤ σ →
        let r := y - Matrix.mulVec X betaTilde;
        (∀ i : Fin p, |Matrix.mulVec (Matrix.transpose X) r i| ≤ lam_p * σ * l2Norm (col X i)) →
        (∀ i : Fin p, |Matrix.mulVec (Matrix.transpose X) r i| ≤
          Real.sqrt (1 + restrictedIsometryConst X 1) * lam_p * σ))

end Audit.A10232s10
