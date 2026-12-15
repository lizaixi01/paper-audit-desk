import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s1

open MeasureTheory

def NonAtomicMeasure {V : Type*} [MeasurableSpace V] (μ : Measure V) : Prop :=
  ∀ A : Set V, MeasurableSet A → μ A ≠ 0 →
    ∃ B : Set V, MeasurableSet B ∧ B ⊆ A ∧ μ B ≠ 0 ∧ μ B < μ A

def IsHUniformHypergraph {V : Type*} (E : Set (Set V)) (h : ℕ) : Prop :=
  ∀ e ∈ E, e.Finite ∧ e.ncard = h

noncomputable def edgeDensity {V : Type*} [MeasurableSpace V] (E : Set (Set V))
    (μ : Measure V) [IsFiniteMeasure μ] (h : ℕ) (W : Fin h → Set V) : ℝ :=
  ((Measure.pi (fun _ : Fin h => μ))
    {x : Fin h → V | (∀ i, x i ∈ W i) ∧ Set.range x ∈ E}).toReal /
    ∏ i, (μ (W i)).toReal

def IsDisjointTuple {V : Type*} {h : ℕ} (W : Fin h → Set V) : Prop :=
  ∀ i j, i ≠ j → Disjoint (W i) (W j)

def IsSuperregular {V : Type*} [MeasurableSpace V] (E : Set (Set V))
    (μ : Measure V) [IsFiniteMeasure μ] {h : ℕ} (X : Fin h → Set V)
    (γ δ : ℝ) : Prop :=
  IsDisjointTuple X ∧
    ∀ Y : Fin h → Set V, (∀ i, Y i ⊆ X i) →
      γ * ∏ i, (μ (X i)).toReal ≤ ∏ i, (μ (Y i)).toReal →
      δ ≤ edgeDensity E μ h Y

def claim_1 : Prop :=
  ∀ {V : Type*} [MeasurableSpace V] {h : ℕ} (E : Set (Set V))
    (μ : Measure V) [IsFiniteMeasure μ] (c δ γ : ℝ) (W : Fin h → Set V),
    IsHUniformHypergraph E h →
    NonAtomicMeasure μ →
    (∀ i, MeasurableSet (W i)) →
    IsDisjointTuple W →
    edgeDensity E μ h W = c →
    ¬ IsSuperregular E μ W δ γ →
    ∃ Z : Fin h → Set V, (∀ i, Z i ⊆ W i) ∧
      (δ * γ / (2 : ℝ) ^ h) * ∏ i, (μ (W i)).toReal ≤ ∏ i, (μ (Z i)).toReal ∧
      c + (c - 2 * δ) * (γ / (1 - γ)) ≤ edgeDensity E μ h Z

end Audit.A3555s1
