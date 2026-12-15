import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s21

open MeasureTheory ProbabilityTheory

noncomputable def bernoulliMeasure (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Measure Bool :=
  (PMF.bernoulli ⟨τ, hτ0⟩ hτ1).toMeasure

noncomputable def samplingMeasure (N : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Measure (Fin N → Bool) :=
  MeasureTheory.Measure.pi (fun _ => bernoulliMeasure τ hτ0 hτ1)

noncomputable def randomFreqSet (N : ℕ) (x : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun k => x k = true)

noncomputable def dft (N : ℕ) (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, f t * Complex.exp (-2 * ↑Real.pi * Complex.I * (k : ℝ) * (t : ℝ) / (N : ℝ))

noncomputable def signVec (N : ℕ) (f : Fin N → ℂ) (t : Fin N) : ℂ :=
  if f t = 0 then 0 else f t / (‖f t‖ : ℂ)

noncomputable def Hmat (N : ℕ) (T : Finset (Fin N)) (Ω : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun t t' =>
    if t' ∈ T ∧ t ≠ t' then
      - ∑ ω ∈ Ω, Complex.exp (2 * ↑Real.pi * Complex.I * (ω : ℝ) * ((t : ℝ) - (t' : ℝ)) / (N : ℝ))
    else 0

noncomputable def restrictMat (N : ℕ) (T : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun t => if t ∈ T then (1 : ℂ) else 0)

noncomputable def SnMat (N : ℕ) (T : Finset (Fin N)) (Ω : Finset (Fin N)) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ m ∈ Finset.Icc 1 n,
    ((Ω.card : ℝ)⁻¹ : ℂ) ^ m • ((Hmat N T Ω) * (restrictMat N T)) ^ m

noncomputable def Pzero (N : ℕ) (f : Fin N → ℂ) (T : Finset (Fin N))
    (Ω : Finset (Fin N)) (n : ℕ) (t : Fin N) : ℂ :=
  (SnMat N T Ω n).mulVec (signVec N f) t

noncomputable def Qzero (N : ℕ) (f : Fin N → ℂ) (T : Finset (Fin N))
    (Ω : Finset (Fin N)) (n : ℕ) (t : Fin N) : ℂ :=
  (SnMat N T Ω (n - 1)).mulVec (signVec N f) t

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (M α τ : ℝ) (n : ℕ) (f : Fin N → ℂ) (T : Finset (Fin N)),
    (hM : 0 < M) → (hα : 0 < α) → (hα1 : α < 1) → (hτ0 : 0 < τ) → (hτ1 : τ < 1) →
    (hn : 1 ≤ n) →
    (hT : T = Finset.univ.filter (fun t => f t ≠ 0)) →
    (hgood : ∃ αM : ℝ, αM ≤ α ∧
      (T.card : ℝ) ≤
        (αM ^ 2 / (2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ))) * (τ * (N : ℝ)) / (n : ℝ) ∧
      (αM ^ 2 / (2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ))) * (τ * (N : ℝ)) / (n : ℝ) <
        (T.card : ℝ) + 1) →
    let μ : Measure (Fin N → Bool) := samplingMeasure N τ hτ0.le hτ1.le
    let εM : ℝ := Real.sqrt (2 * M * Real.log (N : ℝ) / (τ * (N : ℝ)))
    let εn : ℝ :=
      2 * (1 - εM) ^ (-(2 * (n : ℝ))) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) *
        α ^ (2 * n) * (0.42 : ℝ) ^ (-(2 * (n : ℝ)))
    let BM : Set (Fin N → Bool) :=
      {x | ((randomFreqSet N x).card : ℝ) < (1 - εM) * (τ * (N : ℝ))}
    (∀ t : Fin N, ∃ At : Set (Fin N → Bool), MeasurableSet At ∧
      μ At > ENNReal.ofReal (1 - εn) ∧
      ∀ x ∈ At ∩ BMᶜ,
        ‖Pzero N f T (randomFreqSet N x) n t‖ < 0.91 ∧
        ‖Qzero N f T (randomFreqSet N x) n t‖ < 0.91) ∧
    μ {x | ∃ t : Fin N, 0.91 < ‖Pzero N f T (randomFreqSet N x) n t‖} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-M) + (N : ℝ) * εn) ∧
    μ {x | ∃ t : Fin N, 0.91 < ‖Qzero N f T (randomFreqSet N x) n t‖} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-M) + (N : ℝ) * εn)

end Audit.A3370s21
