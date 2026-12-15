import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s5

noncomputable def l1norm {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ i, |x i|

noncomputable def matVec {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (x : Fin m → ℝ) : Fin p → ℝ :=
  fun i => ∑ j, F i j * x j

noncomputable def subMat {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (T : Finset (Fin m))
    (c : ↥T → ℝ) : Fin p → ℝ :=
  fun i => ∑ j : ↥T, F i j.1 * c j

noncomputable def e2norm {k : ℕ} (x : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, (x i) ^ 2)

noncomputable def e2normT {m : ℕ} (T : Finset (Fin m)) (c : ↥T → ℝ) : ℝ :=
  Real.sqrt (∑ j : ↥T, (c j) ^ 2)

def IsRestrictedIsometryConstant {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) (δ : ℝ) :
    Prop :=
  ∀ T : Finset (Fin m), T.card ≤ S → ∀ c : ↥T → ℝ,
    (1 - δ) * (e2normT T c) ^ 2 ≤ (e2norm (subMat F T c)) ^ 2 ∧
      (e2norm (subMat F T c)) ^ 2 ≤ (1 + δ) * (e2normT T c) ^ 2

def IsRestrictedOrthogonalityConstant {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ)
    (θ : ℝ) : Prop :=
  ∀ T T' : Finset (Fin m), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c : ↥T → ℝ, ∀ c' : ↥T' → ℝ,
      |∑ i, subMat F T c i * subMat F T' c' i| ≤ θ * e2normT T c * e2normT T' c'

noncomputable def restrictedIsometryConstant {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) :
    ℝ := sInf {δ : ℝ | IsRestrictedIsometryConstant F S δ}

noncomputable def restrictedOrthogonalityConstant {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ)
    (S S' : ℕ) : ℝ := sInf {θ : ℝ | IsRestrictedOrthogonalityConstant F S S' θ}

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ),
    1 ≤ S → 1 ≤ S' → S ≤ m → S + S' ≤ m → S + S ≤ m →
    restrictedIsometryConstant F S < 1 →
    ∃ K : ℝ, 0 < K ∧
      ∀ (T : Finset (Fin m)) (c : Fin m → ℝ),
        T.card ≤ S → (∀ j, j ∉ T → c j = 0) →
        ∃ (w : Fin p → ℝ) (E : Finset (Fin m)),
          (∑ j, w j * w j = 0 → w = 0) ∧
          (∃ d : Fin m → ℝ, w = matVec F d) ∧
          (∀ j ∈ T, ∑ i, w i * F i j = c j) ∧
          Disjoint E T ∧ E.card ≤ S' ∧
          (∀ j : Fin m, j ∉ T ∪ E →
            |∑ i, w i * F i j| ≤
              restrictedOrthogonalityConstant F S S' /
                ((1 - restrictedIsometryConstant F S) * Real.sqrt (S' : ℝ)) * e2norm c) ∧
          Real.sqrt (∑ j ∈ E, (∑ i, w i * F i j) ^ 2) ≤
            restrictedOrthogonalityConstant F S S /
              (1 - restrictedIsometryConstant F S) * e2norm c ∧
          e2norm w ≤ K * e2norm c

end Audit.A3696s5
