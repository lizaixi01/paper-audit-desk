import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s19

open MeasureTheory

def IsUniformHypergraph {V : Type*} (h : ℕ) (E : Set (Set V)) : Prop :=
  ∀ e : Set V, e ∈ E → Set.Finite e ∧ Set.ncard e = h

def edgeTupleSet {V : Type*} (h : ℕ) (E : Set (Set V)) : Set (Fin h → V) :=
  {v : Fin h → V | Set.range v ∈ E}

def vertexTupleSet {V : Type*} (h : ℕ) (E : Set (Set V)) (X : Fin h → Set V) :
    Set (Fin h → V) :=
  {v : Fin h → V | (∀ i : Fin h, v i ∈ X i) ∧ Set.range v ∈ E}

noncomputable def measureValue {V : Type*} [MeasurableSpace V] (μ : Measure V) (s : Set V) : ℝ :=
  ENNReal.toReal (μ s)

noncomputable def tupleMeasureValue {V : Type*} [MeasurableSpace V] (μ : Measure V) (h : ℕ)
    (S : Set (Fin h → V)) : ℝ :=
  ENNReal.toReal ((Measure.pi (fun _ : Fin h => μ)) S)

noncomputable def hypergraphMeasure {V : Type*} [MeasurableSpace V] (μ : Measure V) (h : ℕ)
    (E : Set (Set V)) : ℝ :=
  tupleMeasureValue μ h (edgeTupleSet h E)

noncomputable def edgeDensity {V : Type*} [MeasurableSpace V] (μ : Measure V) (h : ℕ)
    (E : Set (Set V)) : ℝ :=
  hypergraphMeasure μ h E / (measureValue μ (Set.univ : Set V)) ^ h

noncomputable def restrictedMeasure {V : Type*} [MeasurableSpace V] (μ : Measure V) (h : ℕ)
    (E : Set (Set V)) (X : Fin h → Set V) : ℝ :=
  tupleMeasureValue μ h (vertexTupleSet h E X)

noncomputable def restrictedEdgeDensity {V : Type*} [MeasurableSpace V] (μ : Measure V) (h : ℕ)
    (E : Set (Set V)) (X : Fin h → Set V) : ℝ :=
  restrictedMeasure μ h E X / (∏ i : Fin h, measureValue μ (X i))

def IsNonAtomicMeasure {V : Type*} [MeasurableSpace V] (μ : Measure V) : Prop :=
  ∀ s : Set V, MeasurableSet s → 0 < μ s →
    ∃ t : Set V, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s

def IsSuperregular {V : Type*} [MeasurableSpace V] (μ : Measure V) (h : ℕ)
    (E : Set (Set V)) (γ δ : ℝ) (X : Fin h → Set V) : Prop :=
  ∀ Y : Fin h → Set V,
    (∀ i : Fin h, MeasurableSet (Y i)) →
    (∀ i : Fin h, Y i ⊆ X i) →
    (∏ i : Fin h, measureValue μ (Y i)) ≥
      γ * (∏ i : Fin h, measureValue μ (X i)) →
    restrictedEdgeDensity μ h E Y ≥ δ

def claim_1 : Prop :=
  ∀ (γ δ : ℝ), 0 < γ → 0 < δ → ∀ (h : ℕ), 0 < h →
    ∃ α : ℝ, 0 < α ∧
      ∀ (V : Type) [MeasurableSpace V] (E : Set (Set V)) (μ : Measure V),
        IsUniformHypergraph h E →
        (μ (Set.univ : Set V)) < ⊤ →
        IsNonAtomicMeasure μ →
        MeasurableSet (edgeTupleSet h E) →
        edgeDensity μ h E ≥ 8 * δ →
        ∃ X : Fin h → Set V,
          (∀ i : Fin h, MeasurableSet (X i)) ∧
          (∀ i j : Fin h, i ≠ j → Disjoint (X i) (X j)) ∧
          IsSuperregular μ h E γ δ X ∧
          (∏ i : Fin h, measureValue μ (X i)) ≥
            α * (measureValue μ (Set.univ : Set V)) ^ h

end Audit.A3555s19
