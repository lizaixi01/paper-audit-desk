import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s73

def BetaClopen (G : Type) (A : Set G) : Set (Ultrafilter G) :=
  {p : Ultrafilter G | A ∈ p}

def BetaTopology (G : Type) : TopologicalSpace (Ultrafilter G) :=
  TopologicalSpace.generateFrom
    {S : Set (Ultrafilter G) | ∃ A : Set G, S = BetaClopen G A}

noncomputable def BetaMeasurableSpace (G : Type) : MeasurableSpace (Ultrafilter G) :=
  letI : TopologicalSpace (Ultrafilter G) := BetaTopology G;
  MeasurableSpace.generateFrom {S : Set (Ultrafilter G) | IsOpen S}

abbrev BetaMeasure (G : Type) : Type :=
  @MeasureTheory.Measure (Ultrafilter G) (BetaMeasurableSpace G)

def setSymmDiff {G : Type} (S T : Set G) : Set G :=
  (S \ T) ∪ (T \ S)

def rightMulSet (G : Type) [Mul G] (S : Set G) (g : G) : Set G :=
  {x : G | ∃ y : G, y ∈ S ∧ x = y * g}

def leftMulSet (G : Type) [Mul G] (g : G) (S : Set G) : Set G :=
  {x : G | ∃ y : G, y ∈ S ∧ x = g * y}

def TendsToZeroNat (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |u N| < ε

noncomputable def IsTwoSidedFolnerSequence (G : Type) [Group G]
    (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ g : G,
    TendsToZeroNat (fun N : ℕ =>
      (Set.ncard (setSymmDiff ((Φ N : Set G))
        (rightMulSet G (Φ N : Set G) g)) : ℝ) / ((Φ N).card : ℝ)) ∧
    TendsToZeroNat (fun N : ℕ =>
      (Set.ncard (setSymmDiff ((Φ N : Set G))
        (leftMulSet G g (Φ N : Set G))) : ℝ) / ((Φ N).card : ℝ))

noncomputable def densityRatio (G : Type) [Group G]
    (Φ : ℕ → Finset G) (A : Set G) (N : ℕ) : ℝ :=
  (Set.ncard (A ∩ (Φ N : Set G)) : ℝ) / ((Φ N).card : ℝ)

noncomputable def upperDensity (G : Type) [Group G]
    (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  sInf {a : ℝ | ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → densityRatio G Φ A N ≤ a}

noncomputable def HasPositiveDensity (G : Type) [Group G]
    (Φ : ℕ → Finset G) (A : Set G) : Prop :=
  ∃ d : ℝ, 0 < d ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |densityRatio G Φ A N - d| < ε

noncomputable def IsEssential (G : Type) [Group G]
    (Φ : ℕ → Finset G) (p : Ultrafilter G) : Prop :=
  ∀ E : Set G, E ∈ p → 0 < upperDensity G Φ E

noncomputable def BorelSigma (K : Type) [TopologicalSpace K] : MeasurableSpace K :=
  MeasurableSpace.generateFrom {S : Set K | IsOpen S}

abbrev BorelMeasure (K : Type) [TopologicalSpace K] : Type :=
  @MeasureTheory.Measure K (BorelSigma K)

def topologicalBoundary {K : Type} [TopologicalSpace K] (U : Set K) : Set K :=
  closure U \ interior U

noncomputable def IsHaarProbabilityMeasure (K : Type) [Group K] [TopologicalSpace K]
    (μ : BorelMeasure K) : Prop :=
  letI : MeasurableSpace K := BorelSigma K;
  μ Set.univ = 1 ∧
  ∀ g : K, MeasureTheory.Measure.map (fun x : K => g * x) μ = μ

noncomputable def IsBohrSet (G : Type) [Group G] (B : Set G) : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : Group K) (_ : CompactSpace K)
    (_ : T2Space K) (_ : IsTopologicalGroup K) (a : G →* K) (U : Set K),
    letI : MeasurableSpace K := BorelSigma K;
    IsOpen U ∧ U.Nonempty ∧
      (∃ μ : BorelMeasure K,
        IsHaarProbabilityMeasure K μ ∧ μ (topologicalBoundary U) = 0) ∧
      B = a ⁻¹' U

noncomputable def avgSquare (G : Type) (Φ : ℕ → Finset G)
    (f : G → ℂ) (N : ℕ) : ℝ :=
  (∑ g ∈ Φ N, Complex.normSq (f g)) / ((Φ N).card : ℝ)

noncomputable def upperAvgSquare (G : Type) (Φ : ℕ → Finset G)
    (f : G → ℂ) : ℝ :=
  sInf {a : ℝ | ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → avgSquare G Φ f N ≤ a}

noncomputable def MemL2 (G : Type) (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, avgSquare G Φ f N ≤ C

noncomputable def besNorm (G : Type) (Φ : ℕ → Finset G) (f : G → ℂ) : ℝ :=
  Real.sqrt (upperAvgSquare G Φ f)

def conjugateTransposeMatrix (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => star (A j i)

def IsUnitaryMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A * conjugateTransposeMatrix n A = 1 ∧
  conjugateTransposeMatrix n A * A = 1

def IsUnitaryRepresentation (G : Type) [Group G] (n : ℕ)
    (M : G → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ g : G, IsUnitaryMatrix n (M g)) ∧
  M 1 = 1 ∧
  ∀ g h : G, M (g * h) = M g * M h

def IsMatrixCoefficient (G : Type) [Group G] (a : G → ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧
  ∃ M : G → Matrix (Fin n) (Fin n) ℂ,
    IsUnitaryRepresentation G n M ∧
    ∃ v w : Fin n → ℂ, ∀ g : G,
      a g = ∑ i : Fin n, v i * star (∑ j : Fin n, M g i j * w j)

noncomputable def IsBesAlmostPeriodic (G : Type) [Group G]
    (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ a : G → ℂ, IsMatrixCoefficient G a ∧
      besNorm G Φ (fun g : G => f g - a g) < ε

noncomputable def InBes (G : Type) [Group G]
    (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  MemL2 G Φ f ∧ IsBesAlmostPeriodic G Φ f

noncomputable def indicatorComplex (G : Type) (B : Set G) : G → ℂ :=
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  fun g : G => if g ∈ B then (1 : ℂ) else 0

noncomputable def IsWeakStarAccumulation (G : Type) [Group G]
    (Φ : ℕ → Finset G) (μ : BetaMeasure G) : Prop :=
  letI : MeasurableSpace (Ultrafilter G) := BetaMeasurableSpace G;
  μ Set.univ = 1 ∧
  ∀ (F : List (Set G)) (ε : ℝ), 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ,
    N₀ ≤ N ∧ ∀ A : Set G, A ∈ F →
      |densityRatio G Φ A N - ENNReal.toReal (μ (BetaClopen G A))| < ε

noncomputable def AlmostEveryPhi (G : Type) [Group G]
    (Φ : ℕ → Finset G) (P : Ultrafilter G → Prop) : Prop :=
  letI : MeasurableSpace (Ultrafilter G) := BetaMeasurableSpace G;
  ∀ μ : BetaMeasure G, IsWeakStarAccumulation G Φ μ →
    μ {p : Ultrafilter G | P p} = 1

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Φ : ℕ → Finset G),
    IsTwoSidedFolnerSequence G Φ →
      (AlmostEveryPhi G Φ (fun p : Ultrafilter G => IsEssential G Φ p)) ∧
      (∀ B : Set G, IsBohrSet G B → B.Nonempty →
        InBes G Φ (indicatorComplex G B) ∧ HasPositiveDensity G Φ B)

end Audit.A3307s73
