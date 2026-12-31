import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s38

noncomputable def vecSqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

noncomputable def vecInner {m : ℕ} (v w : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, v i * w i

noncomputable def l1Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, |v i|

def SupportIn {p : ℕ} (v : Fin p → ℝ) (T : Finset (Fin p)) : Prop :=
  ∀ i : Fin p, v i ≠ 0 → i ∈ T

def SparseVector (p S : ℕ) (v : Fin p → ℝ) : Prop :=
  (Finset.univ.filter fun i : Fin p => v i ≠ 0).card ≤ S

def restrictedIsometrySet {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : Set ℝ :=
  {d : ℝ |
    0 ≤ d ∧
    ∀ (T : Finset (Fin p)), T.card ≤ k → ∀ c : Fin p → ℝ,
      SupportIn c T →
        (1 - d) * vecSqNorm c ≤ vecSqNorm (Matrix.mulVec X c) ∧
        vecSqNorm (Matrix.mulVec X c) ≤ (1 + d) * vecSqNorm c}

noncomputable def restrictedIsometryConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : ℝ :=
  sInf (restrictedIsometrySet X k)

def restrictedOrthogonalitySet {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) : Set ℝ :=
  {t : ℝ |
    0 ≤ t ∧
    ∀ (T T' : Finset (Fin p)), T.card ≤ k → T'.card ≤ l → T ∩ T' = ∅ →
      ∀ c c' : Fin p → ℝ, SupportIn c T → SupportIn c' T' →
        |vecInner (Matrix.mulVec X c) (Matrix.mulVec X c')| ≤
          t * Real.sqrt (vecSqNorm c) * Real.sqrt (vecSqNorm c')}

noncomputable def restrictedOrthogonalityConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) : ℝ :=
  sInf (restrictedOrthogonalitySet X k l)

noncomputable def adjointMulVec {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin n → ℝ) : Fin p → ℝ :=
  Matrix.mulVec (Matrix.transpose X) v

def IsDantzigSelector {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (b : Fin p → ℝ) : Prop :=
  (∀ i : Fin p, |adjointMulVec X (y - Matrix.mulVec X b) i| ≤ lam) ∧
  (∀ c : Fin p → ℝ,
    (∀ i : Fin p, |adjointMulVec X (y - Matrix.mulVec X c) i| ≤ lam) →
      l1Norm b ≤ l1Norm c)

noncomputable def lambdaP (p : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (p : ℝ))

noncomputable def sgnReal (x : ℝ) : ℝ :=
  x / |x|

noncomputable def softThreshold (lam x : ℝ) : ℝ :=
  max (|x| - lam) 0 * sgnReal x

def claim_1 : Prop :=
  ∀ (p S : ℕ) (hpos : 0 < p) (hS : 3 * S ≤ p)
    (X : Matrix (Fin p) (Fin p) ℝ)
    (β : Fin p → ℝ),
    SparseVector p S β →
    ((Matrix.transpose X) * X = (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      X * (Matrix.transpose X) = (1 : Matrix (Fin p) (Fin p) ℝ)) →
    restrictedIsometryConstant X (2 * S) = 0 →
    restrictedOrthogonalityConstant X S (2 * S) = 0 →
    ∀ (z y : Fin p → ℝ),
      y = Matrix.mulVec X β + z →
      (∀ i : Fin p, |adjointMulVec X z i| ≤ lambdaP p) →
      ∀ βhat : Fin p → ℝ,
        IsDantzigSelector X y (lambdaP p) βhat →
          (∀ j : Fin p,
            βhat j = softThreshold (lambdaP p) (adjointMulVec X y j)) ∧
          vecSqNorm (fun i : Fin p => β i - βhat i) ≤
            ∑ i : Fin p, min ((β i) ^ 2) (4 * (lambdaP p) ^ 2)

end Audit.A10232s38
