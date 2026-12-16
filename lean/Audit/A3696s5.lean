import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s5

noncomputable def coeffNormSq {J : Type*} [DecidableEq J] (T : Finset J) (c : J → ℝ) : ℝ :=
  ∑ j ∈ T, (c j) ^ 2

noncomputable def sumVec {J : Type*} [DecidableEq J] {p : ℕ}
    (v : J → EuclideanSpace ℝ (Fin p)) (T : Finset J) (c : J → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ j ∈ T, (c j) • v j

noncomputable def deltaSet {J : Type*} [DecidableEq J] {p : ℕ}
    (v : J → EuclideanSpace ℝ (Fin p)) (S : ℕ) : Set ℝ :=
  {d | ∀ T : Finset J, T.card ≤ S → ∀ c : J → ℝ,
    (1 - d) * coeffNormSq T c ≤ ‖sumVec v T c‖ ^ 2 ∧
    ‖sumVec v T c‖ ^ 2 ≤ (1 + d) * coeffNormSq T c}

noncomputable def paperDelta {J : Type*} [DecidableEq J] {p : ℕ}
    (v : J → EuclideanSpace ℝ (Fin p)) (S : ℕ) : ℝ :=
  sInf (deltaSet v S)

noncomputable def thetaSet {J : Type*} [DecidableEq J] {p : ℕ}
    (v : J → EuclideanSpace ℝ (Fin p)) (S S' : ℕ) : Set ℝ :=
  {t | ∀ T T' : Finset J, Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c c' : J → ℝ,
      |@inner ℝ (EuclideanSpace ℝ (Fin p)) _ (sumVec v T c) (sumVec v T' c')| ≤
      t * Real.sqrt (coeffNormSq T c) * Real.sqrt (coeffNormSq T' c')}

noncomputable def paperTheta {J : Type*} [DecidableEq J] {p : ℕ}
    (v : J → EuclideanSpace ℝ (Fin p)) (S S' : ℕ) : ℝ :=
  sInf (thetaSet v S S')

noncomputable def paperThetaS {J : Type*} [DecidableEq J] {p : ℕ}
    (v : J → EuclideanSpace ℝ (Fin p)) (S : ℕ) : ℝ :=
  paperTheta v S S

def claim_1 : Prop :=
  ∀ (J : Type*) [Fintype J] [DecidableEq J] (p : ℕ)
    (v : J → EuclideanSpace ℝ (Fin p)) (S S' : ℕ),
    1 ≤ S → 1 ≤ S' → S ≤ Fintype.card J → S + S' ≤ Fintype.card J →
    paperDelta v S < 1 →
    ∃ K : ℝ, 0 < K ∧
    ∀ (T : Finset J) (c : J → ℝ), T.card ≤ S → (∀ j : J, j ∉ T → c j = 0) →
    ∃ w : EuclideanSpace ℝ (Fin p),
      w ∈ Submodule.span ℝ (Set.range v) ∧
      (∀ j : J, j ∈ T →
        @inner ℝ (EuclideanSpace ℝ (Fin p)) _ w (v j) = c j) ∧
      ∃ E : Finset J, Disjoint E T ∧ E.card ≤ S' ∧
        (∀ j : J, j ∉ T ∪ E →
          |@inner ℝ (EuclideanSpace ℝ (Fin p)) _ w (v j)| ≤
          paperTheta v S S' / ((1 - paperDelta v S) * Real.sqrt (S' : ℝ)) *
          Real.sqrt (coeffNormSq T c)) ∧
        (Real.sqrt (∑ j ∈ E,
          |@inner ℝ (EuclideanSpace ℝ (Fin p)) _ w (v j)| ^ 2) ≤
          paperThetaS v S / (1 - paperDelta v S) *
          Real.sqrt (coeffNormSq T c)) ∧
        ‖w‖ ≤ K * Real.sqrt (coeffNormSq T c)

end Audit.A3696s5
