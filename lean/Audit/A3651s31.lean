import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s31

open Set
open scoped BigOperators

noncomputable def currentCorrelation (C cj aj AA γ : ℝ) : ℝ :=
  cj - γ * aj

noncomputable def joiningCandidates (A : Set ℕ) (C AA : ℝ) (c a : ℕ → ℝ) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ j, j ∉ A ∧
    ((γ = (C - c j) / (AA - a j) ∧
      currentCorrelation C (c j) (a j) AA γ = C - γ * AA) ∨
     (γ = (C + c j) / (AA + a j) ∧
      currentCorrelation C (c j) (a j) AA γ = -(C - γ * AA)))}

noncomputable def firstJoiningTime (A : Set ℕ) (C AA : ℝ) (c a : ℕ → ℝ) : ℝ :=
  sInf (joiningCandidates A C AA c a)

noncomputable def newActiveSet (A : Set ℕ) (j : ℕ) : Set ℕ :=
  insert j A

noncomputable def newMaximumCorrelation (C AA γ : ℝ) : ℝ :=
  C - γ * AA

def claim_1 : Prop :=
  ∀ (A : Set ℕ) (C AA : ℝ) (c a : ℕ → ℝ),
    A.Nonempty →
    (∀ j ∈ A, |c j| = C) →
    (∀ j ∉ A, |c j| < C) →
    AA ≠ 0 →
    (∀ j, j ∉ A → AA - a j ≠ 0 ∧ AA + a j ≠ 0) →
    (joiningCandidates A C AA c a).Nonempty →
    IsLeast (joiningCandidates A C AA c a) (firstJoiningTime A C AA c a) →
    ∃ j, j ∉ A ∧
      ((firstJoiningTime A C AA c a = (C - c j) / (AA - a j) ∧
        currentCorrelation C (c j) (a j) AA (firstJoiningTime A C AA c a) =
          C - firstJoiningTime A C AA c a * AA) ∨
       (firstJoiningTime A C AA c a = (C + c j) / (AA + a j) ∧
        currentCorrelation C (c j) (a j) AA (firstJoiningTime A C AA c a) =
          -(C - firstJoiningTime A C AA c a * AA))) ∧
      |currentCorrelation C (c j) (a j) AA (firstJoiningTime A C AA c a)| =
        |newMaximumCorrelation C AA (firstJoiningTime A C AA c a)| ∧
    newActiveSet A j = A ∪ {j} ∧
    newMaximumCorrelation C AA (firstJoiningTime A C AA c a) =
      C - firstJoiningTime A C AA c a * AA

end Audit.A3651s31
