import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s39

open scoped BigOperators

noncomputable def classMean {m p : ℕ} (X : Fin m → Fin p → ℝ) (j : Fin p) : ℝ :=
  (∑ i : Fin m, X i j) / (m : ℝ)

noncomputable def overallMean {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) (j : Fin p) : ℝ :=
  ((∑ i : Fin n1, X1 i j) + (∑ i : Fin n2, X2 i j)) /
    ((n1 : ℝ) + (n2 : ℝ))

noncomputable def featureSD {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) (j : Fin p) : ℝ :=
  Real.sqrt
    (((∑ i : Fin n1, (X1 i j - overallMean X1 X2 j) ^ 2) +
        (∑ i : Fin n2, (X2 i j - overallMean X1 X2 j) ^ 2)) /
      ((n1 : ℝ) + (n2 : ℝ) - 1))

noncomputable def sisOmega {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) (j : Fin p) : ℝ :=
  ((n1 : ℝ) * classMean X1 j - (n2 : ℝ) * classMean X2 j) /
    featureSD X1 X2 j

noncomputable def pooledVar {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) (j : Fin p) : ℝ :=
  (((∑ i : Fin n1, (X1 i j - classMean X1 j) ^ 2) +
      (∑ i : Fin n2, (X2 i j - classMean X2 j) ^ 2)) /
    ((n1 : ℝ) + (n2 : ℝ) - 2))

noncomputable def twoSampleT {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) (j : Fin p) : ℝ :=
  (classMean X1 j - classMean X2 j) /
    (Real.sqrt (pooledVar X1 X2 j) *
      Real.sqrt ((1 : ℝ) / (n1 : ℝ) + (1 : ℝ) / (n2 : ℝ)))

def absScore {p : ℕ} (f : Fin p → ℝ) (j : Fin p) : ℝ :=
  |f j|

def IsTop {p : ℕ} (score : Fin p → ℝ) (d : ℕ) (S : Finset (Fin p)) : Prop :=
  S.card = d ∧ ∀ i ∈ S, ∀ j : Fin p, j ∉ S → score j ≤ score i

def Standardized {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) : Prop :=
  ∀ j : Fin p, overallMean X1 X2 j = 0 ∧ featureSD X1 X2 j = 1

def NondegeneratePooled {n1 n2 p : ℕ} (X1 : Fin n1 → Fin p → ℝ)
    (X2 : Fin n2 → Fin p → ℝ) : Prop :=
  ∀ j : Fin p, 0 < pooledVar X1 X2 j

def claim_1 : Prop :=
  ∀ (n1 n2 p : ℕ) (X1 : Fin n1 → Fin p → ℝ) (X2 : Fin n2 → Fin p → ℝ),
    2 ≤ n1 → 2 ≤ n2 → n1 = n2 → Standardized X1 X2 →
      NondegeneratePooled X1 X2 →
        (∀ j k : Fin p,
          |sisOmega X1 X2 j| ≤ |sisOmega X1 X2 k| ↔
            |twoSampleT X1 X2 j| ≤ |twoSampleT X1 X2 k|) ∧
        (∀ (d : ℕ) (S : Finset (Fin p)),
          IsTop (absScore (sisOmega X1 X2)) d S ↔
            IsTop (absScore (twoSampleT X1 X2)) d S)

end Audit.A10236s39
