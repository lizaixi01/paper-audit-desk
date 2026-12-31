import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s32

noncomputable def phi (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)

noncomputable def stdGaussian : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume
    (fun x : ℝ => ENNReal.ofReal (phi x))

noncomputable def gaussianVector (n : ℕ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => stdGaussian)

noncomputable def columnInner {n p : ℕ} (z : Fin n → ℝ)
    (X : Fin n → Fin p → ℝ) (j : Fin p) : ℝ :=
  (Finset.univ : Finset (Fin n)).sum
    (fun i : Fin n => z i * X i j)

noncomputable def supAbs {n p : ℕ} (z : Fin n → ℝ)
    (X : Fin n → Fin p → ℝ) : ℝ :=
  sSup (Set.range (fun j : Fin p => |columnInner z X j|))

noncomputable def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (u : ℝ),
    (∀ j : Fin p,
      (Finset.univ : Finset (Fin n)).sum
        (fun i : Fin n => (X i j) ^ 2) = 1) →
    0 < u →
      (gaussianVector n)
          {z : Fin n → ℝ | u < supAbs z X} ≤
        ENNReal.ofReal ((2 : ℝ) * (p : ℝ) * phi u / u)

end Audit.A10232s32
