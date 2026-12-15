import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s5

open MeasureTheory ProbabilityTheory

noncomputable def invGammaLaw (θ : ℝ) : Measure ℝ :=
  Measure.withDensity volume
    (fun x => ENNReal.ofReal (if 0 < x then (Real.Gamma θ)⁻¹ * x ^ (-θ - 1) * Real.exp (-1 / x) else 0))

noncomputable def insAux (η b : ℕ → ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => b ℓ
  | (j + 1) => b (ℓ + j + 1) * (1 + insAux η b ℓ j / η (ℓ + j + 1))

noncomputable def ζVal (η b : ℕ → ℝ) (ℓ k : ℕ) : ℝ := insAux η b ℓ (k - ℓ)

noncomputable def ηpVal (η b : ℕ → ℝ) (ℓ k : ℕ) : ℝ := b k * (1 + η k / ζVal η b ℓ (k - 1))

noncomputable def bpVal (η b : ℕ → ℝ) (ℓ k : ℕ) : ℝ := ((ζVal η b ℓ (k - 1))⁻¹ + (η k)⁻¹)⁻¹

noncomputable def ζRV {Ω : Type*} (η b : ℕ → Ω → ℝ) (ℓ k : ℕ) (ω : Ω) : ℝ :=
  ζVal (fun i => η i ω) (fun i => b i ω) ℓ k

noncomputable def ηpRV {Ω : Type*} (η b : ℕ → Ω → ℝ) (ℓ k : ℕ) (ω : Ω) : ℝ :=
  ηpVal (fun i => η i ω) (fun i => b i ω) ℓ k

noncomputable def bpRV {Ω : Type*} (η b : ℕ → Ω → ℝ) (ℓ k : ℕ) (ω : Ω) : ℝ :=
  bpVal (fun i => η i ω) (fun i => b i ω) ℓ k

def claim_1 : Prop :=
  ∀ (ℓ N : ℕ) (hℓ : 1 ≤ ℓ) (hN : ℓ < N)
    (α β : ℕ → ℝ)
    (hα : ∀ k : ℕ, ℓ < k → k ≤ N → 0 < α k)
    (hβ : ∀ k : ℕ, ℓ ≤ k → k ≤ N → 0 < β k)
    (hsolv : ∀ k : ℕ, ℓ < k → k ≤ N → β k = β ℓ + α k)
    (Ω : Type*) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (_hP : IsProbabilityMeasure P)
    (η b : ℕ → Ω → ℝ)
    (hηm : ∀ k : ℕ, ℓ < k → k ≤ N → Measurable (η k))
    (hbm : ∀ k : ℕ, ℓ ≤ k → k ≤ N → Measurable (b k))
    (hηlaw : ∀ k : ℕ, ℓ < k → k ≤ N → Measure.map (η k) P = invGammaLaw (α k))
    (hblaw : ∀ k : ℕ, ℓ ≤ k → k ≤ N → Measure.map (b k) P = invGammaLaw (β k))
    (hindep : iIndepFun
      (Sum.elim (fun k : {k : ℕ // ℓ < k ∧ k ≤ N} => η k.1)
        (fun k : {k : ℕ // ℓ ≤ k ∧ k ≤ N} => b k.1)) P),
    iIndepFun
      (Sum.elim
        (Sum.elim (fun k : {k : ℕ // ℓ < k ∧ k ≤ N} => ηpRV η b ℓ k.1)
          (fun k : {k : ℕ // ℓ < k ∧ k ≤ N} => bpRV η b ℓ k.1))
        (fun _ : Unit => ζRV η b ℓ N)) P
    ∧ (∀ k : ℕ, ℓ < k → k ≤ N → Measure.map (ηpRV η b ℓ k) P = invGammaLaw (α k))
    ∧ (∀ k : ℕ, ℓ < k → k ≤ N → Measure.map (bpRV η b ℓ k) P = invGammaLaw (β k))
    ∧ Measure.map (ζRV η b ℓ N) P = invGammaLaw (β ℓ)

end Audit.A3546s5
