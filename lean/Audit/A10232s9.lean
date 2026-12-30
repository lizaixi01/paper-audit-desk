import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s9

noncomputable def l2NormSq {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i) ^ 2

noncomputable def l2Norm {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

noncomputable def innerProd {ι : Type} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i

def submatrixCols {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) : Matrix (Fin n) T ℝ :=
  Matrix.submatrix X id (fun j : T => j.1)

noncomputable def restrictedIsometryConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧
    ∀ T : Finset (Fin p), T.card ≤ S → ∀ c : T → ℝ,
      (1 - d) * l2NormSq c ≤
          l2NormSq (Matrix.mulVec (submatrixCols X T) c) ∧
        l2NormSq (Matrix.mulVec (submatrixCols X T) c) ≤
          (1 + d) * l2NormSq c}

noncomputable def restrictedOrthogonalityConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧
    ∀ T T' : Finset (Fin p), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
      ∀ c : T → ℝ, ∀ c' : T' → ℝ,
        |innerProd (Matrix.mulVec (submatrixCols X T) c)
            (Matrix.mulVec (submatrixCols X T') c')| ≤
          t * l2Norm c * l2Norm c'}

def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ),
    S ≤ S' → S + S' ≤ p →
    restrictedIsometryConstant X (S + S') - restrictedIsometryConstant X S' ≤
      restrictedOrthogonalityConstant X S S' ∧
    restrictedOrthogonalityConstant X S S' ≤
      restrictedIsometryConstant X (S + S')

end Audit.A10232s9
