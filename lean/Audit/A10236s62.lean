import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s62

noncomputable def expVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P

noncomputable def covVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expVal P X) * (Y ω - expVal P Y) ∂P

noncomputable def varVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  covVal P X X

noncomputable def trueModel {p : ℕ} (beta : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i => beta i ≠ 0)

noncomputable def respScal {p : ℕ} (beta : Fin p → ℝ) (x : Fin p → ℝ) (e : ℝ) : ℝ :=
  ∑ i : Fin p, beta i * x i + e

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (p : ℕ)
    (beta : Fin p → ℝ)
    (x0 : Ω → Fin p → ℝ)
    (eps0 : Ω → ℝ)
    (hne : (trueModel beta).Nonempty),
    MeasureTheory.IsProbabilityMeasure P →
    Measurable x0 →
    Measurable eps0 →
    ProbabilityTheory.IndepFun x0 eps0 P →
    MeasureTheory.MemLp eps0 2 P →
    (∀ i : Fin p,
      MeasureTheory.MemLp (fun ω => x0 ω i) 2 P ∧
      expVal P (fun ω => x0 ω i) = 0 ∧
      varVal P (fun ω => x0 ω i) = 1) →
    (∀ i ∈ trueModel beta, ∀ j ∈ trueModel beta, i ≠ j →
      covVal P (fun ω => x0 ω i) (fun ω => x0 ω j) = 0) →
    let Y0 : Ω → ℝ := fun ω => respScal beta (x0 ω) (eps0 ω)
    let b : ℝ :=
      (trueModel beta).inf' hne (fun i =>
        |covVal P (fun ω => (beta i)⁻¹ * Y0 ω) (fun ω => x0 ω i)|)
    b = 1

end Audit.A10236s62
