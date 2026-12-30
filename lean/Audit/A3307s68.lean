import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s68

open MeasureTheory

def isFolnerSeq (Φ : PNat → Finset PNat) : Prop :=
  (∀ N : PNat, (Φ N).Nonempty) ∧
    ∀ m : PNat,
      Filter.Tendsto
        (fun N : PNat =>
          ((symmDiff ((Φ N).image (fun n => n + m)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds (0 : ℝ))

def pointwiseErgodicHolds (Φ : PNat → Finset PNat) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    MeasurePreserving T μ μ →
      ∀ f : X → ℂ, Integrable f μ →
        ∃ g : X → ℂ,
          Integrable g μ ∧
            (∀ᵐ x ∂μ, g (T x) = g x) ∧
              (∀ᵐ x ∂μ,
                Filter.Tendsto
                  (fun N : PNat =>
                    (Finset.sum (Φ N) (fun n => f (T^[(n : ℕ)] x))) / ((Φ N).card : ℂ))
                  Filter.atTop (nhds (g x)))

def claim_1 : Prop :=
  (∃ Φ : PNat → Finset PNat, isFolnerSeq Φ ∧ ¬pointwiseErgodicHolds Φ) ∧
    (∀ Φ : PNat → Finset PNat, isFolnerSeq Φ →
      ∃ σ : PNat → PNat, StrictMono σ ∧ pointwiseErgodicHolds (Φ ∘ σ))

end Audit.A3307s68
