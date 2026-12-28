import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s25

open MeasureTheory Matrix
open scoped BigOperators Classical

noncomputable def meanVec {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) (X : Ω → Fin p → ℝ) : Fin p → ℝ :=
  fun i => ∫ ω, X ω i ∂μ

noncomputable def covMatrix {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) (X : Ω → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => ∫ ω, (X ω i - meanVec μ X i) * (X ω j - meanVec μ X j) ∂μ

def IsSymmPosDef {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  A.transpose = A ∧
    ∀ v : Fin p → ℝ, v ≠ 0 →
      0 < ∑ i : Fin p, v i * (Matrix.mulVec A v) i

def IsOrthogonal {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Q.transpose * Q = 1

noncomputable def invSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  if h : ∃ B : Matrix (Fin p) (Fin p) ℝ,
      IsSymmPosDef B ∧ B * B * A = 1 then
    Classical.choose h
  else
    0

def SphericallySymmetric {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) (Z : Ω → Fin p → ℝ) : Prop :=
  ∀ Q : Matrix (Fin p) (Fin p) ℝ, IsOrthogonal Q →
    Measure.map (fun ω => Matrix.mulVec Q (Z ω)) μ = Measure.map Z μ

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ →
    ∀ (p : ℕ), 0 < p →
    ∀ (X : Ω → Fin p → ℝ),
      (∀ i : Fin p, MemLp (fun ω => X ω i) 2 μ) →
      (∀ i : Fin p, ∫ ω, X ω i ∂μ = 0) →
      (∀ i : Fin p, covMatrix μ X i i = 1) →
      IsSymmPosDef (covMatrix μ X) →
      let S : Matrix (Fin p) (Fin p) ℝ := covMatrix μ X
      let Z : Ω → Fin p → ℝ := fun ω => Matrix.mulVec (invSqrt S) (X ω)
      SphericallySymmetric μ Z →
      covMatrix μ Z = 1

end Audit.A10236s25
