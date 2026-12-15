import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3790s7

noncomputable def bernoulliSign (k : ℕ) : MeasureTheory.Measure ℝ :=
  (2 : ENNReal)⁻¹ • (MeasureTheory.Measure.dirac ((1 : ℝ) / Real.sqrt (k : ℝ)) +
    MeasureTheory.Measure.dirac (-((1 : ℝ) / Real.sqrt (k : ℝ))))

noncomputable def rademacherMatrix (k d : ℕ) : MeasureTheory.Measure (Fin k × Fin d → ℝ) :=
  MeasureTheory.Measure.pi (fun _ => bernoulliSign k)

def matApply (k d : ℕ) (q : Fin k × Fin d → ℝ) (x : Fin d → ℝ) (i : Fin k) : ℝ :=
  ∑ j : Fin d, q (i, j) * x j

def sqDist (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∑ l : Fin d, (x l - y l) ^ 2

def jlGood (n d k : ℕ) (ε : ℝ) (v : Fin n → Fin d → ℝ) : Set (Fin k × Fin d → ℝ) :=
  {q | ∀ i j : Fin n,
    (1 - ε) * sqDist d (v i) (v j) ≤
      sqDist k (fun l => matApply k d q (v i) l) (fun l => matApply k d q (v j) l) ∧
    sqDist k (fun l => matApply k d q (v i) l) (fun l => matApply k d q (v j) l) ≤
      (1 + ε) * sqDist d (v i) (v j)}

def claim_1 : Prop :=
  ∀ (n d k : ℕ) (ε : ℝ) (v : Fin n → Fin d → ℝ),
    0 < ε → (24 * Real.log (n : ℝ) / ε ^ 2) ≤ (k : ℝ) →
    (1 : ℝ) - (1 : ℝ) / (n : ℝ) ≤ (rademacherMatrix k d (jlGood n d k ε v)).toReal

end Audit.A3790s7
