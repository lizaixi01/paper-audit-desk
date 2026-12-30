import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s7

def colVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Fin n → ℝ :=
  fun i => X i j

def matVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin p, X i j * v j

def submatVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p))
    (c : {j : Fin p // j ∈ T} → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : {j : Fin p // j ∈ T}, X i j.val * c j

def dotProd {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * v i

noncomputable def l2Norm {α : Type} [Fintype α] (v : α → ℝ) : ℝ :=
  Real.sqrt (∑ i : α, (v i) ^ 2)

def l1Norm {α : Type} [Fintype α] (v : α → ℝ) : ℝ :=
  ∑ i : α, |v i|

def isRICSet {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : Set ℝ :=
  {d : ℝ | ∀ (T : Finset (Fin p)), T.card ≤ S →
    ∀ (c : {j : Fin p // j ∈ T} → ℝ),
      (1 - d) * (l2Norm c) ^ 2 ≤ (l2Norm (submatVec X T c)) ^ 2 ∧
      (l2Norm (submatVec X T c)) ^ 2 ≤ (1 + d) * (l2Norm c) ^ 2}

noncomputable def deltaRIC {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf (isRICSet X S)

def isROCSet {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : Set ℝ :=
  {t : ℝ | ∀ (T T' : Finset (Fin p)), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ (c : {j : Fin p // j ∈ T} → ℝ) (c' : {j : Fin p // j ∈ T'} → ℝ),
      |dotProd (submatVec X T c) (submatVec X T' c')| ≤ t * l2Norm c * l2Norm c'}

noncomputable def thetaROC {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf (isROCSet X S S')

def claim_1 : Prop :=
  ∀ (n p S : ℕ), 0 < n → 0 < S → S + 2 * S ≤ p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      (∀ j : Fin p, l2Norm (colVec X j) = 1) →
      let delta := deltaRIC X (2 * S);
      let theta := thetaROC X S (2 * S);
      delta + theta < 1 →
      ∀ (T : Finset (Fin p)), T.card ≤ S →
        ∀ (cT : Fin p → ℝ), (∀ j : Fin p, j ∉ T → cT j = 0) →
          ∃ (β : Fin p → ℝ),
            (∀ j : Fin p, j ∈ T → dotProd (matVec X β) (colVec X j) = cT j) ∧
            (∀ j : Fin p, j ∉ T →
              |dotProd (matVec X β) (colVec X j)| ≤
                theta / ((1 - delta - theta) * Real.sqrt (S : ℝ)) * l2Norm cT) ∧
            l2Norm β ≤ 1 / (1 - delta - theta) * l2Norm cT ∧
            l1Norm β ≤ Real.sqrt (2 * (S : ℝ)) / (1 - delta - theta) * l2Norm cT

end Audit.A10232s7
