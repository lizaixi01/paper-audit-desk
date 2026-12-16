import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s10

noncomputable def diamE {X : Type*} [PseudoMetricSpace X] (s : Set X) : ENNReal :=
  ⨆ x ∈ s, ⨆ y ∈ s, ENNReal.ofReal (dist x y)

noncomputable def hausdorffMeasureDelta {X : Type*} [PseudoMetricSpace X] (s : Set X) (t : ℝ) (ε : ℝ) : ENNReal :=
  sInf {u : ENNReal | ∃ f : ℕ → Set X, (∀ n, diamE (f n) < ENNReal.ofReal ε) ∧ s ⊆ ⋃ n, f n ∧ u = ∑' n, (diamE (f n)) ^ t}

noncomputable def dimHDelta (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ 1 ≤ hausdorffMeasureDelta (Set.univ : Set X) t ε}

def claim_1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 →
  ∃ delta0 : ℝ, delta0 ∈ Set.Ioo (0 : ℝ) 1 ∧
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X], ∀ δ : ℝ, 0 < δ → δ ≤ delta0 →
  ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
  ∀ E : Set X, diamE E < ENNReal.ofReal (δ / 6) →
    μ E ≤ (diamE E) ^ (c * dimHDelta X δ)

end Audit.A3069s10
