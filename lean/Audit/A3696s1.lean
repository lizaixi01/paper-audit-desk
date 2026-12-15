import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s1

noncomputable def paperVecNorm {J : Type*} [Fintype J] (c : J → ℝ) : ℝ :=
  Real.sqrt (∑ j, c j ^ 2)

noncomputable def paperDot {J : Type*} [Fintype J] (c d : J → ℝ) : ℝ :=
  ∑ j, c j * d j

noncomputable def paperSubNorm {J : Type*} [Fintype J] (T : Finset J)
    (c : J → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ T, c j ^ 2)

noncomputable def paperImage {p J : Type*} [Fintype J]
    (F : Matrix p J ℝ) (T : Finset J) (c : J → ℝ) : p → ℝ :=
  fun i => ∑ j ∈ T, F i j * c j

noncomputable def paperImageNorm {p J : Type*} [Fintype J] [Fintype p]
    (F : Matrix p J ℝ) (T : Finset J) (c : J → ℝ) : ℝ :=
  Real.sqrt (∑ i, paperImage F T c i ^ 2)

noncomputable def paperImageDot {p J : Type*} [Fintype J] [Fintype p]
    (F : Matrix p J ℝ) (T U : Finset J) (c d : J → ℝ) : ℝ :=
  ∑ i, paperImage F T c i * paperImage F U d i

noncomputable def paperDelta {p J : Type*} [Fintype J] [Fintype p]
    (F : Matrix p J ℝ) (S : ℕ) : ℝ :=
  sInf {a : ℝ |
    ∀ T : Finset J, T.card ≤ S →
      ∀ c : J → ℝ,
        (1 - a) * (paperSubNorm T c) ^ 2 ≤
          (paperImageNorm F T c) ^ 2 ∧
        (paperImageNorm F T c) ^ 2 ≤
          (1 + a) * (paperSubNorm T c) ^ 2}

noncomputable def paperTheta {p J : Type*} [Fintype J] [Fintype p]
    (F : Matrix p J ℝ) (S S' : ℕ) : ℝ :=
  sInf {a : ℝ |
    ∀ T U : Finset J, Disjoint T U →
      T.card ≤ S → U.card ≤ S' →
        ∀ c d : J → ℝ,
          |paperImageDot F T U c d| ≤
            a * paperSubNorm T c * paperSubNorm U d}

def claim_1 : Prop :=
  ∀ (p J : Type*) [Fintype J] [Fintype p]
    (F : Matrix p J ℝ) (S S' : ℕ),
    1 ≤ S → 1 ≤ S' → S + S' ≤ Fintype.card J →
      paperTheta F S S' ≤ paperDelta F (S + S') ∧
        paperDelta F (S + S') ≤
          paperTheta F S S' + max (paperDelta F S) (paperDelta F S')

end Audit.A3696s1
