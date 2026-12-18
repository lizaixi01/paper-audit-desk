import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s37

open Filter Set
open scoped BigOperators Classical ENNReal Topology

abbrev Positive := ℕ+
abbrev Windows := ℕ → Finset Positive
abbrev Sequence := Positive → ℂ

noncomputable def relativeDifference {V : Type} (B : Finset V) (move : V → V) : ℝ :=
  (((B \ B.image move) ∪ (B.image move \ B)).card : ℝ) / B.card

def folner (F : Windows) : Prop :=
  (∀ N, (F N).Nonempty) ∧
  ∀ m, Tendsto (fun N => relativeDifference (F N) (· + m)) atTop (𝓝 0)

noncomputable def squaredMean (F : Windows) (f : Sequence) (N : ℕ) : ℝ :=
  (∑ n ∈ F N, ‖f n‖ ^ 2) / (F N).card

noncomputable def besNorm (F : Windows) (f : Sequence) : ℝ≥0∞ :=
  limsup (fun N => ENNReal.ofReal (Real.sqrt (squaredMean F f N))) atTop

def squareIntegrable (F : Windows) (f : Sequence) : Prop :=
  besNorm F f < ⊤

def translate (m : Positive) (f : Sequence) : Sequence := fun n => f (n + m)

def compactAlong (F : Windows) (f : Sequence) : Prop :=
  squareIntegrable F f ∧
  ∀ ε : ℝ, 0 < ε → ∃ K : Positive, ∀ m : Positive,
    ∃ k : Positive, k ≤ K ∧
      besNorm F (translate m f - translate k f) < ENNReal.ofReal ε

open MeasureTheory

def zeroNeighborhood {K : Type} [CommGroup K] [MetricSpace K] (U : Set K) : Prop :=
  letI := borel K
  IsOpen U ∧ (1 : K) ∈ U ∧
    ∃ μ : Measure K, μ.IsHaarMeasure ∧ μ (frontier U) = 0

def bohrZero (B : Set Positive) : Prop :=
  ∃ (K : Type) (_ : CommGroup K) (_ : MetricSpace K), CompactSpace K ∧
    IsTopologicalGroup K ∧ ∃ (a : Positive → K) (U : Set K),
      (∀ m n, a (m + n) = a m * a n) ∧ zeroNeighborhood U ∧ B = a ⁻¹' U

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Windows), folner F → ∀ f : Sequence, compactAlong F f →
    ∀ ε : ℝ, 0 < ε → ∃ B : Set Positive, bohrZero B ∧
      B ⊆ {m | besNorm F (translate m f - f) < ENNReal.ofReal ε}

end Audit.A3307s37
