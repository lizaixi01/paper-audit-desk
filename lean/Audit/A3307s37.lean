import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s37

def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => (((((Φ N).image (fun x => x + m)) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image (fun x => x + m)))).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def besAvg (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (besAvg Φ f) Filter.atTop)

def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, besAvg Φ f N ≤ B

def shiftF (f : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => f (n + m)

def IsCompactAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
    besNorm Φ (shiftF f m - shiftF f k) < ε

def IsBohr0Aux (G : Type) [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (B : Set ℕ) : Prop :=
  ∃ a : ℕ → G, (∀ m n : ℕ, a (m + n) = a m * a n) ∧
  ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ (1 : G) ∈ U ∧
    (∃ μ : MeasureTheory.Measure G, μ.IsHaarMeasure ∧ μ (frontier U) = 0) ∧
    B = a ⁻¹' U

def IsBohr0 (B : Set ℕ) : Prop :=
  ∃ G : Type, ∃ _ : CommGroup G, ∃ _ : TopologicalSpace G, ∃ _ : CompactSpace G,
  ∃ _ : TopologicalSpace.MetrizableSpace G, ∃ _ : MeasurableSpace G, ∃ _ : BorelSpace G,
  @IsBohr0Aux G ‹CommGroup G› ‹TopologicalSpace G› ‹CompactSpace G›
    ‹TopologicalSpace.MetrizableSpace G› ‹MeasurableSpace G› ‹BorelSpace G› B

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), IsFolnerSeq Φ →
  ∀ f : ℕ → ℂ, InL2 Φ f → IsCompactAlong Φ f →
  ∀ ε : ℝ, 0 < ε →
  ∃ Bcomp : Set ℕ, IsBohr0 Bcomp ∧
    Bcomp ⊆ {n : ℕ | besNorm Φ (shiftF f n - f) < ε}

end Audit.A3307s37
