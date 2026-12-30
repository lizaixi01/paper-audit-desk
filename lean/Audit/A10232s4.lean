import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s4

noncomputable def l2Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (v i) ^ 2)

def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |v i|

def innerProd {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * v i

def restrictVec {p : ℕ} (T : Finset (Fin p)) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => if i ∈ T then v i else 0

def matMulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin p, X i j * v j

def submatTransposeMulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (w : Fin n → ℝ) : Fin p → ℝ :=
  restrictVec T (fun j => ∑ i : Fin n, X i j * w i)

noncomputable def restrictedIsometryConst {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf { d : ℝ | ∀ (T : Finset (Fin p)), T.card ≤ S → ∀ (c : Fin p → ℝ),
    (1 - d) * (l2Norm (restrictVec T c)) ^ 2 ≤
      (l2Norm (matMulVec X (restrictVec T c))) ^ 2 ∧
    (l2Norm (matMulVec X (restrictVec T c))) ^ 2 ≤
      (1 + d) * (l2Norm (restrictVec T c)) ^ 2 }

noncomputable def restrictedOrthogonalityConst {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf { t : ℝ | ∀ (T T' : Finset (Fin p)), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ (c c' : Fin p → ℝ),
      |innerProd (matMulVec X (restrictVec T c)) (matMulVec X (restrictVec T' c'))| ≤
        t * l2Norm (restrictVec T c) * l2Norm (restrictVec T' c') }

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      (∀ j : Fin p, l2Norm (fun i : Fin n => X i j) = 1) →
      ∀ (S : ℕ), 0 < S → 3 * S ≤ p →
        ∀ (T0 : Finset (Fin p)), T0.card = S →
          let d := restrictedIsometryConst X (2 * S)
          let th := restrictedOrthogonalityConst X S (2 * S)
          d + th < 1 →
            ∀ (h : Fin p → ℝ),
              ∀ (T1 : Finset (Fin p)),
                T1 ⊆ Finset.univ \ T0 →
                T1.card = S →
                (∀ i ∈ T1, ∀ j ∈ (Finset.univ \ T0) \ T1, |h j| ≤ |h i|) →
                l2Norm (restrictVec (T0 ∪ T1) h) ≤
                  (1 / (1 - d)) *
                    l2Norm (submatTransposeMulVec X (T0 ∪ T1) (matMulVec X h)) +
                  (th / ((1 - d) * (S : ℝ) ^ ((1 : ℝ) / 2))) *
                    l1Norm (restrictVec (Finset.univ \ T0) h) ∧
                (l2Norm h) ^ 2 ≤
                  (l2Norm (restrictVec (T0 ∪ T1) h)) ^ 2 +
                  (S : ℝ)⁻¹ * (l1Norm (restrictVec (Finset.univ \ T0) h)) ^ 2

end Audit.A10232s4
