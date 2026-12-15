import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s3

noncomputable def l2sq {J : Type*} [Fintype J] (c : J → ℝ) : ℝ :=
  ∑ j, c j ^ 2

noncomputable def matVec {p : ℕ} {J : Type*} [Fintype J]
    (F : Matrix (Fin p) J ℝ) (c : J → ℝ) : Fin p → ℝ :=
  fun i => ∑ j, F i j * c j

noncomputable def deltaS {p : ℕ} {J : Type*} [Fintype J]
    (F : Matrix (Fin p) J ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | ∀ T : Finset J, T.card ≤ S → ∀ c : J → ℝ,
    (∀ j, j ∉ T → c j = 0) →
    (1 - δ) * l2sq c ≤ l2sq (matVec F c) ∧ l2sq (matVec F c) ≤ (1 + δ) * l2sq c}

noncomputable def thetaSS {p : ℕ} {J : Type*} [Fintype J]
    (F : Matrix (Fin p) J ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | ∀ T T' : Finset J, Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c c' : J → ℝ, (∀ j, j ∉ T → c j = 0) → (∀ j, j ∉ T' → c' j = 0) →
    |∑ i, matVec F c i * matVec F c' i| ≤
      θ * Real.sqrt (l2sq c) * Real.sqrt (l2sq c')}

noncomputable def thetaS {p : ℕ} {J : Type*} [Fintype J]
    (F : Matrix (Fin p) J ℝ) (S : ℕ) : ℝ :=
  thetaSS F S S

def claim_1 : Prop :=
  ∀ (p : ℕ) (J : Type*) [Fintype J] (F : Matrix (Fin p) J ℝ) (S : ℕ),
    1 ≤ S →
    deltaS F S + thetaS F S + thetaSS F S (2 * S) < 1 →
    ∀ (T : Finset J) (c : J → ℝ),
      (∀ j, j ∉ T → c j = 0) → T.card ≤ S →
      ∀ d : J → ℝ, matVec F d = matVec F c →
        (∑ j, |c j|) ≤ (∑ j, |d j|) ∧
        ((∑ j, |d j|) = (∑ j, |c j|) → d = c)

end Audit.A3696s3
