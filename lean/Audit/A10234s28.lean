import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s28

abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def avgRow {n : ℕ} (a : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, a k l

noncomputable def avgCol {n : ℕ} (a : Fin n → Fin n → ℝ) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, a k l

noncomputable def avgAll {n : ℕ} (a : Fin n → Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ k : Fin n, ∑ l : Fin n, a k l

noncomputable def distMatrix {n d : ℕ} (X : Fin n → Pt d) : Fin n → Fin n → ℝ :=
  fun k l => ‖X k - X l‖

noncomputable def centeredMatrix {n d : ℕ} (X : Fin n → Pt d) :
    Fin n → Fin n → ℝ :=
  fun k l =>
    distMatrix X k l
      - avgRow (distMatrix X) k
      - avgCol (distMatrix X) l
      + avgAll (distMatrix X)

noncomputable def VnSq {n p q : ℕ}
    (X : Fin n → Pt p) (Y : Fin n → Pt q) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredMatrix X k l * centeredMatrix Y k l

noncomputable def RnSq {n p q : ℕ}
    (X : Fin n → Pt p) (Y : Fin n → Pt q) : ℝ :=
  let vx := VnSq X X
  let vy := VnSq Y Y
  let vxy := VnSq X Y
  if 0 < vx * vy then Real.sqrt (vxy / (vx * vy)) else 0

noncomputable def Rn {n p q : ℕ}
    (X : Fin n → Pt p) (Y : Fin n → Pt q) : ℝ :=
  Real.sqrt (RnSq X Y)

noncomputable def spanDim {n d : ℕ} (X : Fin n → Pt d) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range X))

def claim_1 : Prop :=
  ∀ (n p q : ℕ), 0 < n → 0 < p → 0 < q →
    ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω),
      MeasureTheory.IsProbabilityMeasure μ →
      ∀ (X : Ω → Fin n → Pt p)
        (Y : Ω → Fin n → Pt q),
        Measurable X → Measurable Y →
        μ {ω : Ω |
          Rn (X ω) (Y ω) = 1 ∧
          spanDim (X ω) ≠ spanDim (Y ω)} = 0

end Audit.A10234s28
