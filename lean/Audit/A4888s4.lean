import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s4

-- The indices 0, 1, 2, 3 represent p₁, p₂, p₃, p₄ in (2.1).
def translationQuadruples (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
  {q | (∀ i, q i ∈ P) ∧
    dist (q 0) (q 1) = dist (q 2) (q 3) ∧ 0 < dist (q 0) (q 1) ∧
    ∃ v : EuclideanSpace ℝ (Fin 2), q 0 + v = q 2 ∧ q 1 + v = q 3}

-- Each vector, including zero, represents one translation. Count its overlap with P.
def richTranslations (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | k ≤ ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩
    (fun p => p + v) '' (P : Set (EuclideanSpace ℝ (Fin 2)))).ncard}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    (translationQuadruples P).Finite ∧
    (translationQuadruples P).ncard ≤ P.card ^ 3 ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ P.card →
      (richTranslations P k).Finite ∧
      ((richTranslations P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2

end Audit.A4888s4
