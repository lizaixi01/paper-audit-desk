import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s36

noncomputable def indicatorSet (B : Set ℕ) : ℕ → ℂ :=
  Set.indicator B (fun _ : ℕ => (1 : ℂ))

def symmDiffFinset (s t : Finset ℕ) : Finset ℕ :=
  (s \ t) ∪ (t \ s)

def translateFinset (s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  s.image (fun n : ℕ => n + m)

noncomputable def IsFolnerSequence (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, 0 < N → (Φ N).Nonempty) ∧
  (∀ (N : ℕ) (n : ℕ), 0 < N → n ∈ Φ N → 0 < n) ∧
  (∀ m : ℕ, 0 < m →
    Filter.Tendsto
      (fun N : ℕ =>
        ((symmDiffFinset (translateFinset (Φ N) m) (Φ N)).card : ℝ) /
          ((Φ N).card : ℝ))
      Filter.atTop (nhds (0 : ℝ)))

noncomputable def densityTerm (Φ : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ (Φ N : Set ℕ)).ncard : ℝ) / ((Φ N).card : ℝ)

noncomputable def HasDensity (Φ : ℕ → Finset ℕ) (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (densityTerm Φ A) Filter.atTop (nhds d)

noncomputable def averageSquare (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def BesNormLt (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∃ b : ℝ,
      b < ε ^ 2 ∧
        Filter.Eventually (fun N : ℕ => averageSquare Φ f N ≤ b) Filter.atTop

noncomputable def IsTrigonometricPolynomial (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : Fin J → ℂ) (θ : Fin J → ℝ),
    (∀ j : Fin J, 0 ≤ θ j ∧ θ j < 1) ∧
      ∀ n : ℕ,
        a n =
          ∑ j : Fin J,
            c j * Complex.exp ((((2 : ℝ) * Real.pi * θ j * (n : ℝ)) : ℂ) * Complex.I)

noncomputable def BesicovitchAlmostPeriodic (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ a : ℕ → ℂ,
      IsTrigonometricPolynomial a ∧
        BesNormLt Φ (fun n : ℕ => f n - a n) ε

noncomputable def IsHaarProbability {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [MeasurableSpace K] (μ : MeasureTheory.Measure K) : Prop :=
  μ Set.univ = 1 ∧
    ∀ x : K,
      MeasureTheory.Measure.map (fun y : K => x + y) μ = μ

noncomputable def IsBohrSet (B : Set ℕ) : Prop :=
  ∃ (K : Type), ∃ (instAddCommGroup : AddCommGroup K),
    letI : AddCommGroup K := instAddCommGroup
    ∃ (instTopologicalSpace : TopologicalSpace K),
      letI : TopologicalSpace K := instTopologicalSpace
      ∃ (instTopologicalAddGroup : IsTopologicalAddGroup K),
        letI : IsTopologicalAddGroup K := instTopologicalAddGroup
        ∃ (instCompactSpace : CompactSpace K),
          letI : CompactSpace K := instCompactSpace
          ∃ (instMetrizableSpace : TopologicalSpace.MetrizableSpace K),
            letI : TopologicalSpace.MetrizableSpace K := instMetrizableSpace
            ∃ (instT2Space : T2Space K),
              letI : T2Space K := instT2Space
              ∃ (instMeasurableSpace : MeasurableSpace K),
                letI : MeasurableSpace K := instMeasurableSpace
                ∃ (instBorelSpace : BorelSpace K),
                  letI : BorelSpace K := instBorelSpace
                  ∃ (μ : MeasureTheory.Measure K) (a : ℕ →+ K) (U : Set K),
                    IsHaarProbability μ ∧ IsOpen U ∧ U.Nonempty ∧
                      μ (frontier U) = 0 ∧
                        B = {n : ℕ | 0 < n ∧ a n ∈ U}

noncomputable def HasPositiveDensity (Φ : ℕ → Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ HasDensity Φ A d

def claim_1 : Prop :=
  ∀ (B : Set ℕ), IsBohrSet B → B.Nonempty →
    ∀ (Φ : ℕ → Finset ℕ), IsFolnerSequence Φ →
      BesicovitchAlmostPeriodic Φ (indicatorSet B) ∧ HasPositiveDensity Φ B

end Audit.A3307s36
