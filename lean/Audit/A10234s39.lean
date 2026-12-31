import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s39

abbrev RVec (d : ℕ) := Fin d → ℝ

noncomputable def eNorm (d : ℕ) (x : RVec d) : ℝ :=
  Real.sqrt (∑ i : Fin d, x i ^ 2)

noncomputable def innerReal (d : ℕ) (x y : RVec d) : ℝ :=
  ∑ i : Fin d, x i * y i

noncomputable def leb (d : ℕ) : MeasureTheory.Measure (RVec d) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))

noncomputable def cd (d : ℕ) : ℝ :=
  Real.pi ^ ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def weight (p q : ℕ) (t : RVec p) (s : RVec q) : ℝ :=
  1 / (cd p * cd q * (eNorm p t) ^ (1 + p) * (eNorm q s) ^ (1 + q))

noncomputable def charX (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) (t : RVec p) : ℂ :=
  ∫ x : RVec p,
    Complex.exp (Complex.I * (innerReal p t x : ℂ))
    ∂ (MeasureTheory.Measure.map Prod.fst μ)

noncomputable def charY (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) (s : RVec q) : ℂ :=
  ∫ y : RVec q,
    Complex.exp (Complex.I * (innerReal q s y : ℂ))
    ∂ (MeasureTheory.Measure.map Prod.snd μ)

noncomputable def jointChar (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q))
    (t : RVec p) (s : RVec q) : ℂ :=
  ∫ z : RVec p × RVec q,
    Complex.exp
      (Complex.I * ((innerReal p t z.1 + innerReal q s z.2 : ℝ) : ℂ))
    ∂ μ

noncomputable def dCovSq (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) : ℝ :=
  ∫ z : RVec p × RVec q,
    weight p q z.1 z.2 *
      Complex.normSq
        (jointChar p q μ z.1 z.2 -
          charX p q μ z.1 * charY p q μ z.2)
    ∂ (MeasureTheory.Measure.prod (leb p) (leb q))

noncomputable def dVarXSq (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) : ℝ :=
  ∫ z : RVec p × RVec p,
    weight p p z.1 z.2 *
      Complex.normSq
        (charX p q μ (fun i => z.1 i + z.2 i) -
          charX p q μ z.1 * charX p q μ z.2)
    ∂ (MeasureTheory.Measure.prod (leb p) (leb p))

noncomputable def dVarYSq (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) : ℝ :=
  ∫ z : RVec q × RVec q,
    weight q q z.1 z.2 *
      Complex.normSq
        (charY p q μ (fun i => z.1 i + z.2 i) -
          charY p q μ z.1 * charY p q μ z.2)
    ∂ (MeasureTheory.Measure.prod (leb q) (leb q))

noncomputable def dCorSq (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) : ℝ :=
  let vx := dVarXSq p q μ
  let vy := dVarYSq p q μ
  if vx * vy > 0 then
    dCovSq p q μ / Real.sqrt (vx * vy)
  else 0

noncomputable def dCor (p q : ℕ)
    (μ : MeasureTheory.Measure (RVec p × RVec q)) : ℝ :=
  Real.sqrt (dCorSq p q μ)

def affMap (d : ℕ) (a : RVec d) (b : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (x : RVec d) : RVec d :=
  fun i => a i + b * ∑ j : Fin d, C i j * x j

def pairTransform (p q : ℕ)
    (a1 : RVec p) (b1 : ℝ) (C1 : Matrix (Fin p) (Fin p) ℝ)
    (a2 : RVec q) (b2 : ℝ) (C2 : Matrix (Fin q) (Fin q) ℝ)
    (z : RVec p × RVec q) : RVec p × RVec q :=
  (affMap p a1 b1 C1 z.1, affMap q a2 b2 C2 z.2)

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (μ : MeasureTheory.Measure (RVec p × RVec q)),
    MeasureTheory.IsProbabilityMeasure μ →
    MeasureTheory.Integrable (eNorm p)
      (MeasureTheory.Measure.map Prod.fst μ) →
    MeasureTheory.Integrable (eNorm q)
      (MeasureTheory.Measure.map Prod.snd μ) →
  ∀ (a1 : RVec p) (a2 : RVec q) (b1 b2 : ℝ)
    (C1 : Matrix (Fin p) (Fin p) ℝ)
    (C2 : Matrix (Fin q) (Fin q) ℝ),
    b1 ≠ 0 → b2 ≠ 0 →
    C1 * Matrix.transpose C1 = (1 : Matrix (Fin p) (Fin p) ℝ) →
    C2 * Matrix.transpose C2 = (1 : Matrix (Fin q) (Fin q) ℝ) →
    dCor p q
      (MeasureTheory.Measure.map
        (pairTransform p q a1 b1 C1 a2 b2 C2) μ) =
    dCor p q μ

end Audit.A10234s39
