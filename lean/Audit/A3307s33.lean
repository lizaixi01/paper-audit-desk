import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s33

abbrev PosNat := {n : ℕ // 0 < n}

def posAdd (a b : PosNat) : PosNat :=
  ⟨a.1 + b.1, by
    have ha : 0 < a.1 := a.2
    have hb : 0 < b.1 := b.2
    omega⟩

def shiftedFinset (s : Finset PosNat) (m : PosNat) : Finset PosNat :=
  s.image (fun x => posAdd x m)

def symmDiffFinset (s t : Finset PosNat) : Finset PosNat :=
  (s \ t) ∪ (t \ s)

def IsFolner (Φ : PosNat → Finset PosNat) : Prop :=
  (∀ N : PosNat, 0 < (Φ N).card) ∧
    ∀ m : PosNat, ∀ ε : ℝ, 0 < ε →
      ∃ N0 : PosNat, ∀ N : PosNat, N0.1 ≤ N.1 →
        (((symmDiffFinset (shiftedFinset (Φ N) m) (Φ N)).card : ℝ) /
          ((Φ N).card : ℝ)) < ε

noncomputable def densityRatio (Φ : PosNat → Finset PosNat)
    (A : Set PosNat) (N : PosNat) : ℝ :=
  letI : DecidablePred (fun x : PosNat => x ∈ A) := Classical.decPred _
  (((Φ N).filter (fun x : PosNat => x ∈ A)).card : ℝ) / ((Φ N).card : ℝ)

noncomputable def upperDensity (Φ : PosNat → Finset PosNat)
    (A : Set PosNat) : ℝ :=
  sInf {r : ℝ | ∃ N0 : PosNat, ∀ N : PosNat, N0.1 ≤ N.1 → densityRatio Φ A N ≤ r}

structure BetaPoint where
  ultra : Ultrafilter PosNat

def principalUltrafilter (n : PosNat) : Ultrafilter PosNat :=
  (pure n : Ultrafilter PosNat)

def principalPoint (n : PosNat) : BetaPoint :=
  ⟨principalUltrafilter n⟩

def isEssential (Φ : PosNat → Finset PosNat) (p : BetaPoint) : Prop :=
  ∀ E : Set PosNat, E ∈ p.ultra → 0 < upperDensity Φ E

def essSet (Φ : PosNat → Finset PosNat) : Set BetaPoint :=
  {p : BetaPoint | isEssential Φ p}

def betaClosure (A : Set PosNat) : Set BetaPoint :=
  {p : BetaPoint | A ∈ p.ultra}

instance betaTopologicalSpace : TopologicalSpace BetaPoint :=
  TopologicalSpace.generateFrom
    {S : Set BetaPoint | ∃ A : Set PosNat, S = betaClosure A}

instance betaMeasurableSpace : MeasurableSpace BetaPoint :=
  MeasurableSpace.generateFrom {S : Set BetaPoint | IsOpen S}

noncomputable def pointMass (p : BetaPoint) : MeasureTheory.Measure BetaPoint :=
  MeasureTheory.Measure.dirac p

noncomputable def muN (Φ : PosNat → Finset PosNat) (N : PosNat) :
    MeasureTheory.Measure BetaPoint :=
  ((Φ N).card : ENNReal)⁻¹ •
    ∑ n ∈ Φ N, pointMass (principalPoint n)

noncomputable def IsRadonProbabilityMeasure
    (μ : MeasureTheory.Measure BetaPoint) : Prop :=
  μ Set.univ = 1 ∧
    ∀ S : Set BetaPoint, MeasurableSet S →
      (μ S = sSup {r : ENNReal |
        ∃ K : Set BetaPoint, IsCompact K ∧ K ⊆ S ∧ r = μ K}) ∧
      (μ S = sInf {r : ENNReal |
        ∃ U : Set BetaPoint, IsOpen U ∧ S ⊆ U ∧ r = μ U})

noncomputable def IsWeakStarAccumulation (Φ : PosNat → Finset PosNat)
    (μ : MeasureTheory.Measure BetaPoint) : Prop :=
  ∀ F : Finset (BetaPoint → ℝ),
    (∀ f : BetaPoint → ℝ, f ∈ F → Continuous f) →
      ∀ ε : ℝ, 0 < ε → ∀ N0 : PosNat, ∃ N : PosNat, N0.1 ≤ N.1 ∧
        ∀ f : BetaPoint → ℝ, f ∈ F →
          |MeasureTheory.integral μ f -
            MeasureTheory.integral (muN Φ N) f| < ε

noncomputable def MSet (Φ : PosNat → Finset PosNat) :
    Set (MeasureTheory.Measure BetaPoint) :=
  {μ | IsRadonProbabilityMeasure μ ∧ IsWeakStarAccumulation Φ μ}

noncomputable def phiAlmostEverywhere (Φ : PosNat → Finset PosNat)
    (P : Set BetaPoint) : Prop :=
  MeasurableSet P ∧
    ∀ μ : MeasureTheory.Measure BetaPoint, μ ∈ MSet Φ → μ P = 1

def claim_1 : Prop :=
  ∀ Φ : PosNat → Finset PosNat, IsFolner Φ →
    phiAlmostEverywhere Φ (essSet Φ)

end Audit.A3307s33
