import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s3

open MeasureTheory
open scoped BigOperators

abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

noncomputable def charFun (d : ℕ) (ν : Measure (Euc d)) (t : Euc d) : ℂ :=
  ∫ x : Euc d, Complex.exp (Complex.I * (inner ℝ t x : ℂ)) ∂ν

noncomputable def jointCharFun (p q : ℕ) (μ : Measure (Euc p × Euc q))
    (t : Euc p) (s : Euc q) : ℂ :=
  ∫ z : Euc p × Euc q,
    Complex.exp
      (Complex.I * ((inner ℝ t z.1 + inner ℝ s z.2 : ℝ) : ℂ)) ∂μ

noncomputable def margX (p q : ℕ) (μ : Measure (Euc p × Euc q)) : Measure (Euc p) :=
  Measure.map Prod.fst μ

noncomputable def margY (p q : ℕ) (μ : Measure (Euc p × Euc q)) : Measure (Euc q) :=
  Measure.map Prod.snd μ

noncomputable def cConst (d : ℕ) : ℝ :=
  Real.rpow Real.pi ((1 + (d : ℝ)) / 2) /
    Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def distCovSq (p q : ℕ) (μ : Measure (Euc p × Euc q)) : ℝ :=
  (1 / (cConst p * cConst q)) *
    ∫ z : Euc p × Euc q,
      (‖jointCharFun p q μ z.1 z.2 -
          charFun p (margX p q μ) z.1 * charFun q (margY p q μ) z.2‖ ^ 2)
        / (‖z.1‖ ^ (p + 1) * ‖z.2‖ ^ (q + 1))
      ∂(volume : Measure (Euc p × Euc q))

noncomputable def distCov (p q : ℕ) (μ : Measure (Euc p × Euc q)) : ℝ :=
  Real.sqrt (distCovSq p q μ)

noncomputable def rowMean {n : ℕ} (a : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, a k l

noncomputable def colMean {n : ℕ} (a : Fin n → Fin n → ℝ) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, a k l

noncomputable def grandMean {n : ℕ} (a : Fin n → Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, a k l

noncomputable def centeredMatrix {n : ℕ}
    (a : Fin n → Fin n → ℝ) (k l : Fin n) : ℝ :=
  a k l - rowMean a k - colMean a l + grandMean a

noncomputable def empXMat (p n : ℕ) (x : Fin n → Euc p)
    (k l : Fin n) : ℝ :=
  ‖x k - x l‖

noncomputable def empYMat (q n : ℕ) (y : Fin n → Euc q)
    (k l : Fin n) : ℝ :=
  ‖y k - y l‖

noncomputable def empDistCovSq (p q n : ℕ)
    (x : Fin n → Euc p) (y : Fin n → Euc q) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredMatrix (empXMat p n x) k l *
        centeredMatrix (empYMat q n y) k l

noncomputable def empDistCov (p q n : ℕ)
    (x : Fin n → Euc p) (y : Fin n → Euc q) : ℝ :=
  Real.sqrt (empDistCovSq p q n x y)

noncomputable def IsIidSample {Ω : Type} [MeasurableSpace Ω]
    {α : Type} [MeasurableSpace α] (P : Measure Ω) (μ : Measure α)
    (Z : ℕ → Ω → α) : Prop :=
  ∀ n : ℕ,
    Measure.map (fun ω : Ω => fun i : Fin n => Z (i : ℕ) ω) P =
      Measure.pi (fun _ : Fin n => μ)

noncomputable def sampleEmpDistCov {Ω : Type} (p q n : ℕ)
    (Z : ℕ → Ω → Euc p × Euc q) (ω : Ω) : ℝ :=
  empDistCov p q n
    (fun i : Fin n => (Z (i : ℕ) ω).1)
    (fun i : Fin n => (Z (i : ℕ) ω).2)

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (μ : Measure (Euc p × Euc q)),
    IsProbabilityMeasure μ →
    Integrable (fun x : Euc p => ‖x‖) (margX p q μ) →
    Integrable (fun y : Euc q => ‖y‖) (margY p q μ) →
  ∀ (Ω : Type) [MeasurableSpace Ω],
  ∀ (P : Measure Ω),
    IsProbabilityMeasure P →
  ∀ (Z : ℕ → Ω → Euc p × Euc q),
    (∀ i : ℕ, Measurable (Z i)) →
    IsIidSample P μ Z →
    ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n : ℕ => sampleEmpDistCov p q n Z ω)
        Filter.atTop (nhds (distCov p q μ))

end Audit.A10234s3
