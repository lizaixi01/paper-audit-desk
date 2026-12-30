import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s5

noncomputable def l1Norm {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, |v i|

noncomputable def l2Norm {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i) ^ 2)

def submatrixCols {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) :
    Matrix (Fin n) {j : Fin p // j ∈ T} ℝ :=
  Matrix.of (fun i j => X i j.1)

noncomputable def restrictedIsometryConst {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {d : ℝ | ∀ (T : Finset (Fin p)), T.card ≤ S →
    ∀ (c : {j : Fin p // j ∈ T} → ℝ),
      (1 - d) * (l2Norm c) ^ 2 ≤ (l2Norm ((submatrixCols X T).mulVec c)) ^ 2 ∧
      (l2Norm ((submatrixCols X T).mulVec c)) ^ 2 ≤ (1 + d) * (l2Norm c) ^ 2}

def claim_1 : Prop :=
  ∀ (n p S : ℕ), 0 < n → 0 < p → 0 < S →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      (∀ j : Fin p, l2Norm (fun i : Fin n => X i j) = 1) →
      let δ : ℝ := restrictedIsometryConst X (2 * S);
      ∀ (β : Fin p → ℝ),
        l2Norm (X.mulVec β) ≤
          Real.sqrt (1 + δ) * (l2Norm β + (2 * (S : ℝ)) ^ (-(1 / 2 : ℝ)) * l1Norm β)

end Audit.A10232s5
