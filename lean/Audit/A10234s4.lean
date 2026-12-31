import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s4

open MeasureTheory


abbrev Euclid (p : ℕ) := EuclideanSpace ℝ (Fin p)

noncomputable def distanceConstant (d : ℕ) : ℝ :=
  Real.pi ^ ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def charFun {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → Euclid p) (t : Euclid p) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (inner ℝ t (X ω) : ℂ)) ∂P

noncomputable def jointCharFun {Ω : Type} [MeasurableSpace Ω] {p q : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → Euclid p) (Y : Ω → Euclid q)
    (t : Euclid p) (s : Euclid q) : ℂ :=
  ∫ ω, Complex.exp
    (Complex.I * ((inner ℝ t (X ω) : ℂ) + (inner ℝ s (Y ω) : ℂ))) ∂P

noncomputable def productVolume (p q : ℕ) :
    MeasureTheory.Measure (Euclid p × Euclid q) :=
  MeasureTheory.Measure.prod
    (volume : MeasureTheory.Measure (Euclid p))
    (volume : MeasureTheory.Measure (Euclid q))

noncomputable def dCovSq {Ω : Type} [MeasurableSpace Ω] {p q : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → Euclid p) (Y : Ω → Euclid q) : ℝ :=
  ∫ z : Euclid p × Euclid q,
      ‖jointCharFun P X Y z.1 z.2 -
          charFun P X z.1 * charFun P Y z.2‖ ^ 2 /
        (distanceConstant p * distanceConstant q *
          ‖z.1‖ ^ (1 + p) * ‖z.2‖ ^ (1 + q))
    ∂(productVolume p q)

noncomputable def dVarSq {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → Euclid p) : ℝ :=
  dCovSq (p := p) (q := p) P X X

noncomputable def dCorSq {Ω : Type} [MeasurableSpace Ω] {p q : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → Euclid p) (Y : Ω → Euclid q) : ℝ :=
  let vx := dVarSq P X
  let vy := dVarSq P Y
  let vxy := dCovSq (p := p) (q := q) P X Y
  if 0 < vx * vy then vxy / Real.sqrt (vx * vy) else 0

noncomputable def sampleRowAverage {Ω : Type} {p n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (k : Fin n) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, ‖Xs k ω - Xs l ω‖

noncomputable def sampleColumnAverage {Ω : Type} {p n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (l : Fin n) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, ‖Xs k ω - Xs l ω‖

noncomputable def sampleGrandAverage {Ω : Type} {p n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (ω : Ω) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n, ‖Xs k ω - Xs l ω‖

noncomputable def Aentry {Ω : Type} {p n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (k l : Fin n) (ω : Ω) : ℝ :=
  ‖Xs k ω - Xs l ω‖
    - sampleRowAverage Xs k ω
    - sampleColumnAverage Xs l ω
    + sampleGrandAverage Xs ω

noncomputable def Bentry {Ω : Type} {q n : ℕ}
    (Ys : Fin n → Ω → Euclid q) (k l : Fin n) (ω : Ω) : ℝ :=
  ‖Ys k ω - Ys l ω‖
    - sampleRowAverage Ys k ω
    - sampleColumnAverage Ys l ω
    + sampleGrandAverage Ys ω

noncomputable def empDCovSq {Ω : Type} {p q n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (Ys : Fin n → Ω → Euclid q)
    (ω : Ω) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n,
      Aentry Xs k l ω * Bentry Ys k l ω

noncomputable def empDVarSq {Ω : Type} {p n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (ω : Ω) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n, (Aentry Xs k l ω) ^ 2

noncomputable def empDCorSq {Ω : Type} {p q n : ℕ}
    (Xs : Fin n → Ω → Euclid p) (Ys : Fin n → Ω → Euclid q)
    (ω : Ω) : ℝ :=
  let vx := empDVarSq Xs ω
  let vy := empDVarSq Ys ω
  let vxy := empDCovSq Xs Ys ω
  if 0 < vx * vy then vxy / Real.sqrt (vx * vy) else 0

def initialSample {Ω E : Type} (seq : ℕ → Ω → E) (n : ℕ) :
    Fin n → Ω → E :=
  fun k => seq (k.val + 1)

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (Xs : ℕ → Ω → Euclid p) (Ys : ℕ → Ω → Euclid q),
    (∀ k : ℕ, Measurable (Xs k)) →
    (∀ k : ℕ, Measurable (Ys k)) →
    ProbabilityTheory.iIndepFun
      (fun k : ℕ => fun ω : Ω => (Xs k ω, Ys k ω)) P →
    (∀ k : ℕ,
      MeasureTheory.Measure.map
          (fun ω : Ω => (Xs k ω, Ys k ω)) P =
        MeasureTheory.Measure.map
          (fun ω : Ω => (Xs 1 ω, Ys 1 ω)) P) →
    MeasureTheory.Integrable
      (fun ω : Ω => ‖Xs 1 ω‖ + ‖Ys 1 ω‖) P →
    ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n : ℕ =>
          empDCorSq (initialSample Xs n) (initialSample Ys n) ω)
        Filter.atTop
        (nhds (dCorSq P (Xs 1) (Ys 1)))

end Audit.A10234s4
