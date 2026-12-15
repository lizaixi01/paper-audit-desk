import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s3

abbrev SN (N : ℕ) : Type := Fin N → ℝ

abbrev TN (N : ℕ) : Type := Fin N → Fin N → ℝ

def zentry {N : ℕ} (y : SN N) (z : TN N) (k : Fin N) (l : Fin N) : ℝ :=
  if k.val + 1 = N then y l else z k l

def insertBottom {N : ℕ} (y : SN N) (z : TN N) : TN N :=
  fun k l => zentry y z k l

noncomputable def Kdensity {N : ℕ} (θ : Fin N → ℝ) (y : SN N) (z : TN N) : ℝ :=
  ∏ k : Fin N, ∏ l : Fin N,
    if h : l.val ≤ k.val ∧ k.val + 1 < N then
      (z k l / zentry y z ⟨k.val + 1, h.2⟩ l) ^ (θ ⟨k.val + 1, h.2⟩ - θ l) *
      Real.exp (-(z k l / zentry y z ⟨k.val + 1, h.2⟩ l) -
        zentry y z ⟨k.val + 1, h.2⟩ ⟨l.val + 1, by omega⟩ / z k l) *
      (z k l)⁻¹
    else 1

noncomputable def Kkernel {N : ℕ} (θ : Fin N → ℝ) (y : SN N) :
    MeasureTheory.Measure (TN N) :=
  MeasureTheory.Measure.map (insertBottom y)
    (MeasureTheory.volume.withDensity fun z => ENNReal.ofReal (Kdensity θ y z))

noncomputable def wfunc {N : ℕ} (θ : Fin N → ℝ) (y : SN N) : ℝ :=
  (Kkernel θ y Set.univ).toReal

noncomputable def Pkernel {N : ℕ} (hatθ : ℕ → ℝ) (θ : Fin N → ℝ) (n : ℕ)
    (y : SN N) : MeasureTheory.Measure (SN N) :=
  MeasureTheory.volume.withDensity fun t => ENNReal.ofReal
    ((∏ i : Fin N, if h : i.val + 1 < N then
        Real.exp (-(t ⟨i.val + 1, h⟩ / y i)) else 1) *
     ∏ j : Fin N,
        (Real.Gamma (hatθ n + θ j))⁻¹ *
        (y j / t j) ^ (hatθ n + θ j) *
        Real.exp (-(y j / t j)) * (t j)⁻¹)

noncomputable def PbarKernel {N : ℕ} (hatθ : ℕ → ℝ) (θ : Fin N → ℝ) (n : ℕ)
    (y : SN N) : MeasureTheory.Measure (SN N) :=
  (Pkernel hatθ θ n y).withDensity fun t =>
    ENNReal.ofReal (wfunc θ t / wfunc θ y)

noncomputable def KbarKernel {N : ℕ} (θ : Fin N → ℝ) (y : SN N) :
    MeasureTheory.Measure (TN N) :=
  ENNReal.ofReal (wfunc θ y)⁻¹ • Kkernel θ y

def claim_1 : Prop :=
  ∀ (N n : ℕ), 0 < N → 1 ≤ n →
  ∀ (hatθ : ℕ → ℝ) (θ : Fin N → ℝ),
    (∀ m : ℕ, ∀ j : Fin N, 0 < hatθ m + θ j) →
    ∀ (Pi : TN N → MeasureTheory.Measure (TN N)),
      (∀ y : SN N, (∀ j : Fin N, 0 < y j) → 0 < wfunc θ y) →
      (∀ y : SN N, (∀ j : Fin N, 0 < y j) →
        (MeasureTheory.Measure.bind (Pkernel hatθ θ n y) (Kkernel θ) =
          MeasureTheory.Measure.bind (Kkernel θ y) Pi)) →
      ∀ y : SN N, (∀ j : Fin N, 0 < y j) →
        (MeasureTheory.Measure.bind (PbarKernel hatθ θ n y) (KbarKernel θ) =
          MeasureTheory.Measure.bind (KbarKernel θ y) Pi)

end Audit.A3546s3
