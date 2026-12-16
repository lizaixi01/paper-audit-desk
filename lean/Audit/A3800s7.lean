import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s7

noncomputable def rademacherEntry (k : ℕ) (b : Bool) : ℝ :=
  if b then 1 / Real.sqrt (k : ℝ) else -(1 / Real.sqrt (k : ℝ))

noncomputable def rademacherMatrix (k d : ℕ) (s : Fin k → Fin d → Bool) :
    Fin k → Fin d → ℝ :=
  fun a i => rademacherEntry k (s a i)

noncomputable def projectedVector (k d : ℕ)
    (Q : Fin k → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin k → ℝ :=
  fun a => ∑ i, Q a i * x i

noncomputable def vectorDistanceSquared {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (x i - y i) ^ 2

noncomputable def projectedDistanceSquared (k d : ℕ)
    (Q : Fin k → Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a, (projectedVector k d Q x a - projectedVector k d Q y a) ^ 2

noncomputable def rademacherGood (k d n : ℕ) (ε : ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Fin k → Fin d → Bool) : Prop :=
  let Q := rademacherMatrix k d s
  ∀ i j : Fin n,
    (1 - ε) * vectorDistanceSquared (v i) (v j) ≤
      projectedDistanceSquared k d Q (v i) (v j) ∧
    projectedDistanceSquared k d Q (v i) (v j) ≤
      (1 + ε) * vectorDistanceSquared (v i) (v j)

noncomputable def rademacherProbability (n k d : ℕ) (ε : ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact
    let good : Finset (Fin k → Fin d → Bool) :=
      Finset.univ.filter (fun s => rademacherGood k d n ε v s)
    (good.card : ℝ) / (Fintype.card (Fin k → Fin d → Bool) : ℝ)

def claim_1 : Prop :=
  ∀ (n k d : ℕ), 0 < n →
    ∀ ε : ℝ, 0 < ε →
      24 * Real.log (n : ℝ) / ε ^ 2 ≤ k →
      ∀ v : Fin n → EuclideanSpace ℝ (Fin d),
        1 - 1 / (n : ℝ) ≤ rademacherProbability n k d ε v

end Audit.A3800s7
