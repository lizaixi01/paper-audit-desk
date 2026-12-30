import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s6

noncomputable def matVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin p, X i j * v j

def col {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Fin n → ℝ :=
  fun i => X i j

noncomputable def innerProd {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * v i

noncomputable def l2Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, v i ^ 2)

noncomputable def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |v i|

noncomputable def subMatVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (c : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j ∈ T, X i j * c j

noncomputable def subL2Sq {p : ℕ} (T : Finset (Fin p)) (c : Fin p → ℝ) : ℝ :=
  ∑ j ∈ T, c j ^ 2

noncomputable def restrictedIsometryConst {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : ℕ) : ℝ :=
  sInf { δ : ℝ | ∀ (T : Finset (Fin p)) (c : Fin p → ℝ), T.card ≤ S →
    (1 - δ) * subL2Sq T c ≤ (∑ i : Fin n, subMatVec X T c i ^ 2) ∧
    (∑ i : Fin n, subMatVec X T c i ^ 2) ≤ (1 + δ) * subL2Sq T c }

noncomputable def restrictedOrthogonalityConst {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf { θ : ℝ | ∀ (T T' : Finset (Fin p)) (c c' : Fin p → ℝ),
    Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    |innerProd (subMatVec X T c) (subMatVec X T' c')| ≤
      θ * Real.sqrt (subL2Sq T c) * Real.sqrt (subL2Sq T' c') }

def claim_1 : Prop :=
  ∀ (n p S : ℕ), 0 < n → 0 < p → 0 < S → S + 2 * S ≤ p →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ),
    (∀ j : Fin p, l2Norm (col X j) = 1) →
    let δ : ℝ := restrictedIsometryConst X (2 * S);
    let θ : ℝ := restrictedOrthogonalityConst X S (2 * S);
    δ + θ < 1 →
    ∀ (T : Finset (Fin p)) (c : Fin p → ℝ),
      T.card ≤ 2 * S →
      (∀ j : Fin p, j ∉ T → c j = 0) →
      ∃ (β : Fin p → ℝ) (E : Finset (Fin p)),
        (∀ j : Fin p, j ∉ T → β j = 0) ∧
        Disjoint E T ∧
        E.card ≤ S ∧
        (∀ j : Fin p, j ∈ T → innerProd (matVec X β) (col X j) = c j) ∧
        (∀ j : Fin p, j ∉ (T ∪ E) →
          |innerProd (matVec X β) (col X j)| ≤
            (θ / ((1 - δ) * Real.sqrt (S : ℝ))) * l2Norm c) ∧
        ((∑ j ∈ E, |innerProd (matVec X β) (col X j)| ^ 2) ^ ((1 : ℝ) / 2) ≤
          (θ / (1 - δ)) * l2Norm c) ∧
        (l2Norm β ≤ (1 / (1 - δ)) * l2Norm c) ∧
        (l1Norm β ≤ (Real.sqrt (2 * (S : ℝ)) / (1 - δ)) * l2Norm c)

end Audit.A10232s6
