import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s30

noncomputable def euclNorm {p : ℕ} (x : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin p, (x i) ^ 2)

def innerProd {p : ℕ} (t x : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, t i * x i

def sumVec {p : ℕ} (t s : Fin p → ℝ) : Fin p → ℝ :=
  fun i => t i + s i

def addVectors {Ω : Type*} {p : ℕ} (X Y : Ω → Fin p → ℝ) : Ω → Fin p → ℝ :=
  fun ω i => X ω i + Y ω i

noncomputable def charFun {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → Fin p → ℝ) (t : Fin p → ℝ) : ℂ :=
  MeasureTheory.integral μ
    (fun ω => Complex.exp (((innerProd t (X ω) : ℝ) : ℂ) * Complex.I))

noncomputable def jointChar {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X Y : Ω → Fin p → ℝ)
    (t s : Fin p → ℝ) : ℂ :=
  MeasureTheory.integral μ
    (fun ω =>
      Complex.exp
        ((((innerProd t (X ω) + innerProd s (Y ω)) : ℝ) : ℂ) * Complex.I))

def claim_1 : Prop :=
  ∀ (p : ℕ), 0 < p →
  ∀ {Ω : Type*} [MeasurableSpace Ω],
  ∀ (μ : MeasureTheory.Measure Ω), μ Set.univ = 1 →
  ∀ (X Y : Ω → Fin p → ℝ),
    Measurable X →
    Measurable Y →
    MeasureTheory.Integrable (fun ω => euclNorm (X ω)) μ →
    MeasureTheory.Integrable (fun ω => euclNorm (Y ω)) μ →
    ProbabilityTheory.IndepFun X Y μ →
    ∀ t s : Fin p → ℝ,
      let D0 : ℂ :=
        jointChar μ (addVectors X Y) (addVectors X Y) t s -
          charFun μ X (sumVec t s) * charFun μ Y (sumVec t s)
      let D1 : ℂ :=
        jointChar μ X X t s - charFun μ X t * charFun μ X s
      let D2 : ℂ :=
        jointChar μ Y Y t s - charFun μ Y t * charFun μ Y s
      let A : ℂ :=
        jointChar μ (addVectors X Y) (addVectors X Y) t s -
          charFun μ (addVectors X Y) t * charFun μ (addVectors X Y) s
      let B : ℂ :=
        charFun μ X (sumVec t s) * charFun μ Y (sumVec t s) -
          charFun μ X t * charFun μ X s * charFun μ Y t * charFun μ Y s
      let C : ℂ :=
        (charFun μ X (sumVec t s) - charFun μ X t * charFun μ X s) *
            charFun μ Y (sumVec t s) +
          charFun μ X t * charFun μ X s *
            (charFun μ Y (sumVec t s) - charFun μ Y t * charFun μ Y s)
      let D : ℂ :=
        D1 * charFun μ Y (sumVec t s) +
          charFun μ X t * charFun μ X s * D2
      D0 = A ∧ A = B ∧ B = C ∧ C = D

end Audit.A10234s30
