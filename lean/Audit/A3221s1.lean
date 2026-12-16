import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s1

noncomputable def l2norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i) ^ 2)

noncomputable def perExampleGradient {X : Type*} {p : ℕ}
    (loss : (Fin p → ℝ) → X → ℝ) (θ : Fin p → ℝ) (x : X) : Fin p → ℝ :=
  fun i => fderiv ℝ (fun θ' => loss θ' x) θ (Pi.single i 1)

noncomputable def clipGradient {p : ℕ} (C : ℝ) (g : Fin p → ℝ) : Fin p → ℝ :=
  (max 1 (l2norm g / C))⁻¹ • g

noncomputable def bernoulliMeasure (q : ℝ) : MeasureTheory.Measure Bool :=
  ENNReal.ofReal q • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac false

noncomputable def lotMeasure (N : ℕ) (q : ℝ) : MeasureTheory.Measure (Fin N → Bool) :=
  MeasureTheory.Measure.pi (fun _ => bernoulliMeasure q)

noncomputable def gaussianNoiseMeasure (p : ℕ) (v : ℝ) :
    MeasureTheory.Measure (Fin p → ℝ) :=
  MeasureTheory.Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 (Real.toNNReal v))

noncomputable def sgdStep {X : Type*} (N : ℕ) {p : ℕ}
    (loss : (Fin p → ℝ) → X → ℝ) (q : ℝ) (L : ℕ) (C σ η : ℝ)
    (d : Fin N → X) (θ : Fin p → ℝ) : MeasureTheory.Measure (Fin p → ℝ) :=
  (lotMeasure N q).bind (fun s =>
    (gaussianNoiseMeasure p (σ ^ 2 * C ^ 2)).map (fun noise =>
      θ - η • ((L : ℝ)⁻¹ •
        ((∑ i ∈ Finset.univ.filter (fun i => s i = true),
            clipGradient C (perExampleGradient loss θ (d i))) + noise))))

noncomputable def sgdOutput {X : Type*} (N : ℕ) {p : ℕ}
    (loss : (Fin p → ℝ) → X → ℝ) (q : ℝ) (L : ℕ) (C σ : ℝ) (η : ℕ → ℝ)
    (init : MeasureTheory.Measure (Fin p → ℝ)) (d : Fin N → X) :
    ℕ → MeasureTheory.Measure (Fin p → ℝ)
  | 0 => init
  | t + 1 => (sgdOutput N loss q L C σ η init d t).bind (fun θ =>
      sgdStep N loss q L C σ (η t) d θ)

def adjacentDB {X : Type*} {N : ℕ} (d d' : Fin N → X) : Prop :=
  ∃ i, ∀ j, j ≠ i → d j = d' j

def isDiffPrivate {X : Type*} {N p : ℕ} (ε δ : ℝ)
    (M : (Fin N → X) → MeasureTheory.Measure (Fin p → ℝ)) : Prop :=
  ∀ d d' : Fin N → X, adjacentDB d d' →
    ∀ S : Set (Fin p → ℝ), MeasurableSet S →
      M d S ≤ ENNReal.ofReal (Real.exp ε) * M d' S + ENNReal.ofReal δ

def claim_1 : Prop :=
  ∃ c₁ c₂ : ℝ,
    ∀ (X : Type*) [MeasurableSpace X] (N L p T : ℕ) (q : ℝ),
      q = (L : ℝ) / (N : ℝ) →
      ∀ ε : ℝ, ε < c₁ * q ^ 2 * (T : ℝ) →
      ∀ δ : ℝ, 0 < δ →
      ∀ σ : ℝ, σ ≥ c₂ * (q * Real.sqrt ((T : ℝ) * Real.log (1 / δ))) / ε →
      ∀ (loss : (Fin p → ℝ) → X → ℝ) (C : ℝ) (η : ℕ → ℝ)
        (init : MeasureTheory.Measure (Fin p → ℝ)),
        isDiffPrivate ε δ (fun d => sgdOutput N loss q L C σ η init d T)

end Audit.A3221s1
