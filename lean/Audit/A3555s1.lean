import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s1

def NonatomicMeasure {V : Type} [MeasurableSpace V] (μ : MeasureTheory.Measure V) : Prop :=
  ∀ s : Set V, MeasurableSet s → μ s ≠ 0 →
    ∃ t : Set V, t ⊆ s ∧ MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < μ s

noncomputable def edgeMeasure {V : Type} [MeasurableSpace V] [DecidableEq V]
    (μ : MeasureTheory.Measure V) (h : ℕ)
    (E : Set (Finset V)) (W : Fin h → Set V) : ENNReal :=
  MeasureTheory.Measure.pi (fun _ : Fin h => μ)
    {v : Fin h → V | (∀ i : Fin h, v i ∈ W i) ∧ Finset.univ.image v ∈ E}

noncomputable def edgeDensity {V : Type} [MeasurableSpace V] [DecidableEq V]
    (μ : MeasureTheory.Measure V) (h : ℕ)
    (E : Set (Finset V)) (W : Fin h → Set V) : ℝ :=
  (edgeMeasure μ h E W).toReal / Finset.univ.prod (fun i : Fin h => (μ (W i)).toReal)

def Superregular {V : Type} [MeasurableSpace V] [DecidableEq V]
    (μ : MeasureTheory.Measure V) (h : ℕ)
    (E : Set (Finset V)) (γ δ : ℝ) (X : Fin h → Set V) : Prop :=
  ∀ Y : Fin h → Set V,
    (∀ i : Fin h, MeasurableSet (Y i) ∧ Y i ⊆ X i) →
    γ * Finset.univ.prod (fun i : Fin h => (μ (X i)).toReal) ≤
      Finset.univ.prod (fun i : Fin h => (μ (Y i)).toReal) →
    δ ≤ edgeDensity μ h E Y

def claim_1 : Prop :=
  ∀ (h : ℕ), 0 < h →
  ∀ (V : Type) [MeasurableSpace V] [DecidableEq V]
    (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ],
    NonatomicMeasure μ →
    ∀ (E : Set (Finset V)), (∀ e : Finset V, e ∈ E → e.card = h) →
    MeasurableSet {v : Fin h → V | Finset.univ.image v ∈ E} →
    ∀ (W : Fin h → Set V), (∀ i : Fin h, MeasurableSet (W i)) →
    ∀ (c δ γ : ℝ), edgeDensity μ h E W = c →
    ¬ Superregular μ h E δ γ W →
    ∃ Z : Fin h → Set V,
      (∀ i : Fin h, MeasurableSet (Z i) ∧ Z i ⊆ W i) ∧
      (δ * γ / (2 : ℝ) ^ h) * Finset.univ.prod (fun i : Fin h => (μ (W i)).toReal) ≤
        Finset.univ.prod (fun i : Fin h => (μ (Z i)).toReal) ∧
      c + (c - 2 * δ) * (γ / (1 - γ)) ≤ edgeDensity μ h E Z

end Audit.A3555s1
