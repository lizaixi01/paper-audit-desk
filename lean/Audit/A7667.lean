import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7667

open MeasureTheory Set
open scoped Classical ENNReal

abbrev Obs (d : ℕ) := Fin d → ℝ
abbrev Family (X : Type) [MeasurableSpace X] := Set (Measure X)
abbrev Target (X : Type) [MeasurableSpace X] := Measure X → Set X
abbrev Score (X : Type) := X → X → ℝ

variable {X : Type} [MeasurableSpace X]

-- Extended nonnegative risks retain the distinction between infinite and finite expectations.
noncomputable def risk (S : Score X) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (S x y) ∂μ

def scoring (A O : Set X) (S : Score X) :=
  ∀ x ∈ A, Measurable (S x) ∧ ∀ y ∈ O, 0 ≤ S x y

def functional (A : Set X) (C : Family X) (T : Target X) :=
  ∀ μ ∈ C, (T μ).Nonempty ∧ T μ ⊆ A

def consistent (A : Set X) (C : Family X) (T : Target X) (S : Score X) :=
  ∀ μ ∈ C, ∀ t ∈ T μ, ∀ x ∈ A, risk S μ t ≤ risk S μ x

def strictScore (A : Set X) (C : Family X) (T : Target X) (S : Score X) :=
  consistent A C T S ∧
    ∀ μ ∈ C, ∀ t ∈ T μ, ∀ x ∈ A, risk S μ t = risk S μ x → x ∈ T μ

def elicitable (A O : Set X) (C : Family X) (T : Target X) :=
  functional A C T ∧ ∃ S : Score X, scoring A O S ∧ strictScore A C T S

def probFamily (C : Family X) := ∀ μ ∈ C, IsProbabilityMeasure μ

def bayesActs (S : Score X) (μ : Measure X) := {t | ∀ x, risk S μ t ≤ risk S μ x}

def claim_1 : Prop :=
  ∀ (d : ℕ) (D : Set (Obs d)) (C : Family D) (T : Target D) (S : Score D),
    probFamily C → functional univ C T → scoring univ univ S →
    (consistent univ C T S ↔ ∀ μ ∈ C, T μ ⊆ bayesActs S μ)

def claim_2 : Prop :=
  ∀ (d : ℕ) (D : Set (Obs d)) (C : Family D) (T : Target D),
    probFamily C → functional univ C T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (mixMeasure : Measure Ω) (F : Ω → Score D),
    (∀ w, scoring univ univ (F w) ∧ (∀ x, F w x x = 0) ∧ consistent univ C T (F w)) →
    (∀ x y, Measurable (fun w => F w x y)) →
    ∀ S : Score D, scoring univ univ S →
      (∀ x y, ENNReal.ofReal (S x y) = ∫⁻ w, ENNReal.ofReal (F w x y) ∂mixMeasure) →
      consistent univ C T S

def properRule (C : Family X) (R : Measure X → X → ℝ) :=
  ∀ μ ∈ C, ∀ ν ∈ C, (∫⁻ y, ENNReal.ofReal (R μ y) ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (R ν y) ∂μ

def claim_3 : Prop :=
  ∀ (d : ℕ) (D : Set (Obs d)) (C : Family D) (T : Target D) (S : Score D),
    probFamily C → functional univ C T → scoring univ univ S → consistent univ C T S →
    ∀ t : Measure D → D, (∀ μ ∈ C, t μ ∈ T μ) → properRule C (fun μ => S (t μ))

-- For an injection the inverse in S_g is defined on the transformed report space g(D).
def relabel (g : X → X) (T : Target X) : Target X := fun μ => g '' T μ

def claim_4 : Prop :=
  ∀ (d : ℕ) (D : Set (Obs d)) (C : Family D) (T : Target D) (g : D → D),
    probFamily C → functional univ C T → Function.Injective g →
    (elicitable univ univ C T → elicitable (range g) univ C (relabel g T)) ∧
    ∀ (S : Score D) (h : D → D), scoring univ univ S → Function.LeftInverse h g →
      (consistent univ C T S → consistent (range g) C (relabel g T) (fun x => S (h x))) ∧
      (strictScore univ C T S → strictScore (range g) C (relabel g T) (fun x => S (h x)))

noncomputable def weightMass (w : X → ℝ) (μ : Measure X) := ∫⁻ y, ENNReal.ofReal (w y) ∂μ

noncomputable def weightLaw (w : X → ℝ) (μ : Measure X) :=
  (weightMass w μ)⁻¹ • μ.withDensity (fun y => ENNReal.ofReal (w y))

def weightedFamily (w : X → ℝ) (C : Family X) : Family X :=
  {μ | μ ∈ C ∧ 0 < weightMass w μ ∧ weightMass w μ < ⊤ ∧ weightLaw w μ ∈ C}

def weightedScore (w : X → ℝ) (S : Score X) : Score X := fun x y => w y * S x y

def claim_5 : Prop :=
  ∀ (d : ℕ) (D : Set (Obs d)) (C : Family D) (T : Target D) (w : D → ℝ),
    probFamily C → functional univ C T →
    (∃ ν : Measure D, ∀ μ ∈ C, ∃ f : D → ℝ≥0∞, Measurable f ∧ μ = ν.withDensity f) →
    Measurable w → (∀ y, 0 ≤ w y) →
    let B := weightedFamily w C
    let V : Target D := fun μ => T (weightLaw w μ)
    (elicitable univ univ C T → elicitable univ univ B V) ∧
    ∀ S : Score D, scoring univ univ S →
      (consistent univ C T S → consistent univ B V (weightedScore w S)) ∧
      (strictScore univ C T S → strictScore univ B V (weightedScore w S))

noncomputable def blend (p : ℝ) (μ ν : Measure X) :=
  ENNReal.ofReal (1-p) • μ + ENNReal.ofReal p • ν

def claim_6 : Prop :=
  ∀ (d : ℕ) (D : Set (Obs d)) (C : Family D) (T : Target D),
    probFamily C → elicitable univ univ C T →
    ∀ μ ∈ C, ∀ ν ∈ C, ∀ p : ℝ, 0 < p → p < 1 → blend p μ ν ∈ C →
      ∀ t, t ∈ T μ → t ∈ T ν → t ∈ T (blend p μ ν)

-- The functions on I are represented by real functions. Only their values
-- on I are tested, and the laws are carried by I. Choose Borel extensions.
def intervalD (I : Set ℝ) := Convex ℝ I ∧ I.Nonempty

def laws (I : Set ℝ) : Family ℝ := {μ | IsProbabilityMeasure μ ∧ ∀ᵐ y ∂μ, y ∈ I}

def compactLaws (I : Set ℝ) : Family ℝ :=
  {μ | IsProbabilityMeasure μ ∧ ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ᵐ y ∂μ, y ∈ K}

def firstLaws (I : Set ℝ) : Family ℝ :=
  {μ | μ ∈ laws I ∧ Integrable (fun y => y) μ}

def regularScore (I : Set ℝ) (S : Score ℝ) :=
  scoring I I S ∧ (∀ x ∈ I, S x x = 0) ∧
  ∀ y ∈ I, ContinuousOn (fun x => S x y) I ∧
    ∃ h : ℝ → ℝ, ContinuousOn h (I \ {y}) ∧
      ∀ x ∈ I, x ≠ y → HasDerivWithinAt (fun t => S t y) (h x) I x

def supportSlope (I : Set ℝ) (φ g : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, φ x + g x * (y-x) ≤ φ y

def brScore (φ g : ℝ → ℝ) : Score ℝ :=
  fun x y => φ y - φ x - g x * (y-x)

def represents (I : Set ℝ) (S H : Score ℝ) := ∀ x ∈ I, ∀ y ∈ I, S x y = H x y

noncomputable def meanTarget : Target ℝ := fun μ => {∫ y, y ∂μ}
def momentClass (I : Set ℝ) (φ : ℝ → ℝ) : Family ℝ :=
  {μ | μ ∈ firstLaws I ∧ Integrable φ μ}

def claim_7 : Prop :=
  ∀ I : Set ℝ, intervalD I →
    elicitable I I (firstLaws I) meanTarget ∧
    (∀ S, regularScore I S →
      (consistent I (compactLaws I) meanTarget S ↔
        ∃ φ g, ConvexOn ℝ I φ ∧ supportSlope I φ g ∧ represents I S (brScore φ g))) ∧
    ∀ φ g, StrictConvexOn ℝ I φ → supportSlope I φ g →
      strictScore I (momentClass I φ) meanTarget (brScore φ g)

def ratioClass (I : Set ℝ) (r s : ℝ → ℝ) : Family ℝ :=
  {μ | μ ∈ laws I ∧ Integrable r μ ∧ Integrable s μ ∧ Integrable (fun y => y*s y) μ}

noncomputable def ratioTarget (r s : ℝ → ℝ) : Target ℝ :=
  fun μ => {(∫ y, r y ∂μ) / (∫ y, s y ∂μ)}

def ratioLoss (r s φ g : ℝ → ℝ) : Score ℝ :=
  fun x y => s y * (φ y - φ x) - g x * (r y - x*s y) + g y * (r y - y*s y)

def ratioMoments (I : Set ℝ) (r s φ g : ℝ → ℝ) : Family ℝ :=
  {μ | μ ∈ laws I ∧ Integrable r μ ∧ Integrable s μ ∧
    Integrable (fun y => r y * g y) μ ∧ Integrable (fun y => s y * φ y) μ ∧
    Integrable (fun y => y * s y * g y) μ}

def claim_8 : Prop :=
  ∀ (I : Set ℝ) (r s : ℝ → ℝ), intervalD I → Measurable r → Measurable s →
    (∀ y ∈ I, 0 < s y) →
    elicitable I I (ratioClass I r s) (ratioTarget r s) ∧
    (∀ (φ g : ℝ → ℝ) (S : Score ℝ), ConvexOn ℝ I φ → supportSlope I φ g →
      scoring I I S → represents I S (ratioLoss r s φ g) →
      consistent I (ratioMoments I r s φ g) (ratioTarget r s) S ∧
      (StrictConvexOn ℝ I φ → strictScore I (ratioMoments I r s φ g) (ratioTarget r s) S)) ∧
    (ContinuousOn s I → (∀ y ∈ I, r y = y*s y) →
      ∀ S, regularScore I S →
      (consistent I (compactLaws I) (ratioTarget r s) S ↔
        ∃ φ g, ConvexOn ℝ I φ ∧ supportSlope I φ g ∧ represents I S (ratioLoss r s φ g)))

def quantiles (α : ℝ) : Target ℝ :=
  fun μ => {x | μ.real (Iio x) ≤ α ∧ α ≤ μ.real (Iic x)}

noncomputable def quantileLoss (α : ℝ) (g : ℝ → ℝ) : Score ℝ :=
  fun x y => ((if y ≤ x then 1 else 0)-α)*(g x-g y)

def claim_9 : Prop :=
  ∀ (I : Set ℝ) (α : ℝ), intervalD I → 0 < α → α < 1 →
    elicitable I I (laws I) (quantiles α) ∧
    (∀ S, regularScore I S →
      (consistent I (compactLaws I) (quantiles α) S ↔
        ∃ g, MonotoneOn g I ∧ represents I S (quantileLoss α g))) ∧
    ∀ g, StrictMonoOn g I →
      strictScore I {μ | μ ∈ laws I ∧ Integrable g μ} (quantiles α) (quantileLoss α g)

noncomputable def asym (τ x y : ℝ) := |(if y ≤ x then (1:ℝ) else 0)-τ|

def expectiles (τ : ℝ) : Target ℝ :=
  fun μ => {x | τ * (∫ y, max (y-x) 0 ∂μ) = (1-τ) * (∫ y, max (x-y) 0 ∂μ)}

noncomputable def expLoss (τ : ℝ) (φ g : ℝ → ℝ) : Score ℝ :=
  fun x y => asym τ x y * brScore φ g x y

def claim_10 : Prop :=
  ∀ (I : Set ℝ) (τ : ℝ), intervalD I → 0 < τ → τ < 1 →
    elicitable I I (firstLaws I) (expectiles τ) ∧
    (∀ S, regularScore I S →
      (consistent I (compactLaws I) (expectiles τ) S ↔
        ∃ φ g, ConvexOn ℝ I φ ∧ supportSlope I φ g ∧ represents I S (expLoss τ φ g))) ∧
    ∀ φ g, StrictConvexOn ℝ I φ → supportSlope I φ g →
      strictScore I (momentClass I φ) (expectiles τ) (expLoss τ φ g)

def atomicLaws (I : Set ℝ) : Family ℝ :=
  {μ | IsProbabilityMeasure μ ∧ ∃ K : Set ℝ, K.Finite ∧ K ⊆ I ∧ ∀ᵐ y ∂μ, y ∈ K}

-- Absolute continuity and compact support are preserved by finite mixtures;
-- single-component mixtures are included.
def smoothLaws (I : Set ℝ) : Family ℝ :=
  {μ | μ ∈ compactLaws I ∧ μ ≪ volume}

-- Average of the upper tail, with any atom at the quantile split so that
-- the tail mass is exactly 1-α. The excess representation handles ties.
def tailMean (α : ℝ) : Target ℝ :=
  fun μ => {v | ∃ t ∈ quantiles α μ, Integrable (fun y => max (y-t) 0) μ ∧
    v = t + (∫ y, max (y-t) 0 ∂μ)/(1-α)}

def claim_11 : Prop :=
  ∀ (I : Set ℝ) (α : ℝ), intervalD I → 0 < α → α < 1 →
    ∀ C : Family ℝ, C ⊆ laws I → atomicLaws I ⊆ C ∨ smoothLaws I ⊆ C →
      ¬elicitable I I C (tailMean α)

end Audit.A7667
