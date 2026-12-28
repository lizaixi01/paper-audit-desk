import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s18

open MeasureTheory

def IsUniformHypergraph {V : Type*} (h : ℕ) (E : Set (Set V)) : Prop :=
  ∀ e ∈ E, e.Finite ∧ e.Nonempty ∧ e.ncard = h

def IsNonAtomicMeasure {V : Type*} [MeasurableSpace V] (μ : Measure V) : Prop :=
  ∀ A, MeasurableSet A → 0 < μ A →
    ∃ B, B ⊆ A ∧ MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A

def edgeTuples {V : Type*} (h : ℕ) (E : Set (Set V)) : Set (Fin h → V) :=
  {x | Set.range x ∈ E}

noncomputable def productMeasure {V : Type*} [MeasurableSpace V] (h : ℕ)
    (μ : Measure V) : Measure (Fin h → V) :=
  Measure.pi (fun _ : Fin h => μ)

noncomputable def hypergraphMeasure {V : Type*} [MeasurableSpace V] (h : ℕ)
    (E : Set (Set V)) (μ : Measure V) : ENNReal :=
  (productMeasure h μ) (edgeTuples h E)

noncomputable def hypergraphDensity {V : Type*} [MeasurableSpace V] (h : ℕ)
    (E : Set (Set V)) (μ : Measure V) : ENNReal :=
  hypergraphMeasure h E μ / (μ Set.univ) ^ h

noncomputable def tupleEdgeMeasure {V : Type*} [MeasurableSpace V] (h : ℕ)
    (E : Set (Set V)) (μ : Measure V) (A : Fin h → Set V) : ENNReal :=
  (productMeasure h μ)
    {x : Fin h → V | (∀ i : Fin h, x i ∈ A i) ∧ Set.range x ∈ E}

noncomputable def tupleEdgeDensity {V : Type*} [MeasurableSpace V] (h : ℕ)
    (E : Set (Set V)) (μ : Measure V) (A : Fin h → Set V) : ENNReal :=
  tupleEdgeMeasure h E μ A /
    Finset.prod Finset.univ (fun i : Fin h => μ (A i))

def IsEqualMeasurePartition {V : Type*} [MeasurableSpace V] (h : ℕ)
    (μ : Measure V) (A : Fin h → Set V) : Prop :=
  (∀ i : Fin h, MeasurableSet (A i)) ∧
  (∀ i j : Fin h, i ≠ j → Disjoint (A i) (A j)) ∧
  (∀ v : V, ∃ i : Fin h, v ∈ A i) ∧
  (∀ i : Fin h, μ (A i) = μ Set.univ / (h : ENNReal))

def claim_1 : Prop :=
  ∀ {V : Type*} [MeasurableSpace V] (h : ℕ), 0 < h →
    ∀ (E : Set (Set V)) (μ : Measure V),
      IsUniformHypergraph h E →
      μ Set.univ ≠ ⊤ →
      IsNonAtomicMeasure μ →
      MeasurableSet (edgeTuples h E) →
      ∃ A : Fin h → Set V,
        IsEqualMeasurePartition h μ A ∧
          tupleEdgeDensity h E μ A ≥
            hypergraphDensity h E μ / (2 : ENNReal)

end Audit.A3555s18
