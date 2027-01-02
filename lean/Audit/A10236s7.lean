import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s7

noncomputable def stdBasisVec (p : ℕ) (idx : Fin p) : Fin p → ℝ :=
  fun j => if j = idx then 1 else 0

def isOrthogonal {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Q.transpose * Q = 1

def isMoorePenrosePinv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A * B * A = A ∧
  B * A * B = B ∧
  (A * B).transpose = A * B ∧
  (B * A).transpose = B * A

noncomputable def chiSqMeasure (k : ℕ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map (fun w : Fin k → ℝ => ∑ i : Fin k, (w i) ^ 2)
    (MeasureTheory.Measure.pi (fun _ : Fin k => ProbabilityTheory.gaussianReal 0 1))

noncomputable def betaMeasure (alpha beta : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x : ℝ =>
    if 0 < x ∧ x < 1 then
      ENNReal.ofReal
        ((Real.Gamma (alpha + beta) / (Real.Gamma alpha * Real.Gamma beta)) *
          x ^ (alpha - 1) * (1 - x) ^ (beta - 1))
    else 0)

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (Z : Ω → Matrix (Fin n) (Fin p) ℝ)
    (z0 : Ω → Fin p → ℝ)
    (Zpinv : Ω → Matrix (Fin p) (Fin p) ℝ)
    (h1 : 1 ≤ n)
    (hp : n < p),
    MeasureTheory.IsProbabilityMeasure P →
    Measurable Z →
    Measurable z0 →
    ProbabilityTheory.iIndepFun (fun i ω => Z ω i) P →
    (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => Z ω i) z0 P P) →
    MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map z0 P)
      MeasureTheory.volume →
    (∀ Q : Matrix (Fin p) (Fin p) ℝ, isOrthogonal Q →
      MeasureTheory.Measure.map (fun ω => Q.mulVec (z0 ω)) P =
        MeasureTheory.Measure.map z0 P) →
    (∀ ω, isMoorePenrosePinv ((Z ω).transpose * Z ω) (Zpinv ω)) →
    let e1 : Fin p → ℝ := stdBasisVec p ⟨0, lt_trans Nat.zero_lt_one (lt_of_le_of_lt h1 hp)⟩
    let S : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω => Zpinv ω * ((Z ω).transpose * Z ω)
    let lawSe1 : MeasureTheory.Measure ℝ :=
      MeasureTheory.Measure.map (fun ω => dotProduct ((S ω).mulVec e1) e1) P
    lawSe1 =
      MeasureTheory.Measure.map (fun uv : ℝ × ℝ => uv.1 / (uv.1 + uv.2))
        ((chiSqMeasure n).prod (chiSqMeasure (p - n))) ∧
    lawSe1 = betaMeasure ((n : ℝ) / 2) (((p - n : ℕ) : ℝ) / 2)

end Audit.A10236s7
