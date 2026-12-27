import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s28

open MeasureTheory

def isRealValued {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : Prop :=
  Filter.Eventually (fun x : X => (f x).im = 0) (MeasureTheory.ae μ)

def compactAlongMeasure {X : Type} [MeasurableSpace X]
    (μ : Measure X) (T : X → X) (f : X → ℂ) : Prop :=
  MemLp f (2 : ENNReal) μ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, 1 ≤ K ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
            eLpNorm
              (fun x : X =>
                f (Nat.iterate T m x) - f (Nat.iterate T k x))
              (2 : ENNReal) μ ≤ ENNReal.ofReal ε

noncomputable def absFun {X : Type} (f : X → ℂ) : X → ℂ :=
  fun x => Complex.ofReal ‖f x‖

noncomputable def realMinFun {X : Type} (f g : X → ℂ) : X → ℂ :=
  fun x => Complex.ofReal (min (f x).re (g x).re)

noncomputable def realMaxFun {X : Type} (f g : X → ℂ) : X → ℂ :=
  fun x => Complex.ofReal (max (f x).re (g x).re)

def claim_1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    (Measurable T ∧ MeasurePreserving T μ μ) →
      (∀ c : ℂ, compactAlongMeasure μ T (fun _ : X => c)) ∧
      (∀ f : X → ℂ,
        compactAlongMeasure μ T f →
          compactAlongMeasure μ T (absFun f)) ∧
      (∀ f g : X → ℂ,
        isRealValued μ f →
        isRealValued μ g →
        compactAlongMeasure μ T f →
        compactAlongMeasure μ T g →
          compactAlongMeasure μ T (realMinFun f g) ∧
          compactAlongMeasure μ T (realMaxFun f g))

end Audit.A3307s28
