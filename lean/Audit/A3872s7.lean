import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s7

abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

abbrev Noise (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

noncomputable def C11 {n : ℕ} (g : Euc n → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ g ∧ ∀ x y : Euc n, ‖gradient g y - gradient g x‖ ≤ L * ‖y - x‖

noncomputable def optVal {n : ℕ} (g : Euc n → ℝ) : ℝ :=
  sInf (Set.range g)

noncomputable def Df {n : ℕ} (g : Euc n → ℝ) (x1 : Euc n) (L : ℝ) : ℝ :=
  Real.sqrt (2 * (g x1 - optVal g) / L)

noncomputable def DX {n : ℕ} (x1 xstar : Euc n) : ℝ :=
  ‖x1 - xstar‖

noncomputable def gammaVal (n N : ℕ) (L sigma tildeD : ℝ) : ℝ :=
  (1 / Real.sqrt ((n : ℝ) + 4)) *
    if sigma = 0 then
      1 / (4 * L * Real.sqrt ((n : ℝ) + 4))
    else
      min (1 / (4 * L * Real.sqrt ((n : ℝ) + 4)))
        (tildeD / (sigma * Real.sqrt (N : ℝ)))

noncomputable def probDenom (n N : ℕ) (L sigma tildeD : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    (gammaVal n N L sigma tildeD -
      2 * L * ((n : ℝ) + 4) * (gammaVal n N L sigma tildeD) ^ 2)

noncomputable def PRval (n N : ℕ) (L sigma tildeD : ℝ) (k : ℕ) : ℝ :=
  (gammaVal n N L sigma tildeD -
      2 * L * ((n : ℝ) + 4) * (gammaVal n N L sigma tildeD) ^ 2) /
    probDenom n N L sigma tildeD

noncomputable def Bbar (n N : ℕ) (L sigma tildeD Dfval : ℝ) : ℝ :=
  12 * ((n : ℝ) + 4) * L * Dfval ^ 2 / (N : ℝ) +
    4 * sigma * Real.sqrt ((n : ℝ) + 4) / Real.sqrt (N : ℝ) *
      (tildeD + Dfval ^ 2 / tildeD)

noncomputable def Cbar (n N : ℕ) (L sigma tildeD DXval : ℝ) : ℝ :=
  5 * L * ((n : ℝ) + 4) * DXval ^ 2 / (N : ℝ) +
    2 * sigma * Real.sqrt ((n : ℝ) + 4) / Real.sqrt (N : ℝ) *
      (tildeD + DXval ^ 2 / tildeD)

noncomputable def Gmu {n d : ℕ} (F : Euc n → Noise d → ℝ) (mu : ℝ)
    (x : Euc n) (z : Noise d) (u : Euc n) : Euc n :=
  ((F (x + (mu • u)) z - F x z) / mu) • u

noncomputable def gaussDensity (n : ℕ) (u : Euc n) : ℝ :=
  Real.rpow (2 * Real.pi) (-(n : ℝ) / 2) *
    Real.exp (-(1 / 2) * ‖u‖ ^ 2)

noncomputable def stdGauss (n : ℕ) : MeasureTheory.Measure (Euc n) :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume
    (fun u => ENNReal.ofReal (gaussDensity n u))

noncomputable def probOf {Ω : Type} [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ω) (s : Set Ω) : ℝ :=
  (ν s).toReal

noncomputable def hist {d n : ℕ} {Ω : Type}
    (xi : ℕ → Ω → Noise d) (u : ℕ → Ω → Euc n) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i : Fin k,
    (MeasurableSpace.comap (xi (i.val + 1))
        (inferInstance : MeasurableSpace (Noise d)) ⊔
      MeasurableSpace.comap (u (i.val + 1))
        (inferInstance : MeasurableSpace (Euc n)))

noncomputable def histU {d n : ℕ} {Ω : Type}
    (xi : ℕ → Ω → Noise d) (u : ℕ → Ω → Euc n) (k : ℕ) : MeasurableSpace Ω :=
  hist xi u (k - 1) ⊔
    MeasurableSpace.comap (u k) (inferInstance : MeasurableSpace (Euc n))

noncomputable def histXi {d n : ℕ} {Ω : Type}
    (xi : ℕ → Ω → Noise d) (u : ℕ → Ω → Euc n) (k : ℕ) : MeasurableSpace Ω :=
  hist xi u (k - 1) ⊔
    MeasurableSpace.comap (xi k) (inferInstance : MeasurableSpace (Noise d))

def claim_1 : Prop :=
  ∀ (n d : ℕ) (L sigma tildeD : ℝ) (N : ℕ) (mu : ℝ)
    (Ω : Type) [MeasurableSpace Ω],
  ∀ (P : MeasureTheory.Measure (Noise d)),
  MeasureTheory.IsProbabilityMeasure P →
  ∀ (F : Euc n → Noise d → ℝ) (f : Euc n → ℝ) (x1 : Euc n),
  (∀ y : Euc n, f y = MeasureTheory.integral P (fun z => F y z)) →
  (∀ y : Euc n, Measurable (fun z : Noise d => F y z)) →
  (∀ y : Euc n, MeasureTheory.Integrable (fun z : Noise d => F y z) P) →
  Filter.Eventually (fun z : Noise d => C11 (fun y : Euc n => F y z) L)
    (MeasureTheory.ae P) →
  C11 f L →
  (∃ c : ℝ, ∀ y : Euc n, c ≤ f y) →
  ∀ (ν : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure ν →
  ∀ (G : Euc n → Noise d → Euc n),
  (∀ y : Euc n, Measurable (fun z : Noise d => G y z)) →
  ∀ (xi : ℕ → Ω → Noise d) (u : ℕ → Ω → Euc n)
    (R : Ω → ℕ) (x : ℕ → Ω → Euc n),
  (∀ k : ℕ, Measurable (xi k)) →
  (∀ k : ℕ, Measurable (u k)) →
  Measurable R →
  (∀ k : ℕ, Measurable (x k)) →
  (∀ ω : Ω, x 1 ω = x1) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ ω : Ω,
    x (k + 1) ω =
      x k ω -
        (gammaVal n N L sigma tildeD •
          Gmu F mu (x k ω) (xi k ω) (u k ω))) →
  0 < N →
  0 < L →
  0 ≤ sigma →
  0 < tildeD →
  0 < mu →
  (∀ ω : Ω, 1 ≤ R ω ∧ R ω ≤ N) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    probOf ν {ω : Ω | R ω = k} = PRval n N L sigma tildeD k) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∀ s : Set Ω,
      @MeasurableSet Ω (hist xi u N) s →
      (ν ({ω : Ω | R ω = k} ∩ s)).toReal =
        PRval n N L sigma tildeD k * (ν s).toReal) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable (fun ω : Ω => G (x k ω) (xi k ω)) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable (fun ω : Ω => gradient f (x k ω)) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable
      (fun ω : Ω => ‖G (x k ω) (xi k ω) - gradient f (x k ω)‖ ^ 2) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∀ s : Set Ω,
      @MeasurableSet Ω (hist xi u (k - 1)) s →
      (∫ ω in s, G (x k ω) (xi k ω) ∂ν) =
        (∫ ω in s, gradient f (x k ω) ∂ν)) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∀ s : Set Ω,
      @MeasurableSet Ω (hist xi u (k - 1)) s →
      (∫ ω in s,
        ‖G (x k ω) (xi k ω) - gradient f (x k ω)‖ ^ 2 ∂ν) ≤
        sigma ^ 2 * (ν s).toReal) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable
      (fun ω : Ω => F (x k ω) (xi k ω)) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable
      (fun ω : Ω => F (x k ω + (mu • u k ω)) (xi k ω)) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable (fun ω : Ω => f (x k ω)) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    MeasureTheory.Integrable
      (fun ω : Ω => f (x k ω + (mu • u k ω))) ν) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∀ s : Set Ω,
      @MeasurableSet Ω (histU xi u k) s →
      (∫ ω in s, F (x k ω) (xi k ω) ∂ν) =
        (∫ ω in s, f (x k ω) ∂ν)) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∀ s : Set Ω,
      @MeasurableSet Ω (histU xi u k) s →
      (∫ ω in s, F (x k ω + (mu • u k ω)) (xi k ω) ∂ν) =
        (∫ ω in s, f (x k ω + (mu • u k ω)) ∂ν)) →
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∀ φ : Euc n → ℝ, Measurable φ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : Euc n, |φ z| ≤ C) →
      ∀ s : Set Ω,
        @MeasurableSet Ω (histXi xi u k) s →
        (∫ ω in s, φ (u k ω) ∂ν) =
          (∫ z : Euc n, φ z ∂(stdGauss n)) * (ν s).toReal) →
  mu ≤ Df f x1 L / (((n : ℝ) + 4) * Real.sqrt (2 * (N : ℝ))) →
  ((1 / L) *
      (∫ ω : Ω, ‖gradient f (x (R ω) ω)‖ ^ 2 ∂ν) ≤
    Bbar n N L sigma tildeD (Df f x1 L)) ∧
  (∀ xstar : Euc n,
    ConvexOn ℝ Set.univ f →
    f xstar = optVal f →
    mu ≤ DX x1 xstar / Real.sqrt ((n : ℝ) + 4) →
    (∫ ω : Ω, (f (x (R ω) ω) - optVal f) ∂ν) ≤
      Cbar n N L sigma tildeD (DX x1 xstar))

end Audit.A3872s7
