import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s8

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Xi (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def grad {n : ℕ} (f : E n → ℝ) (x : E n) : E n :=
  (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ f x)

noncomputable def gradNormSq {n : ℕ} (f : E n → ℝ) (x : E n) : ℝ :=
  ‖grad f x‖ ^ 2

noncomputable def SmoothL {n : ℕ} (f : E n → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ f ∧
    (∀ x y : E n, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) ∧
    Continuous (fun x : E n => grad f x)

noncomputable def objective {n d : ℕ} (F : E n → Xi d → ℝ)
    (ν : MeasureTheory.Measure (Xi d)) (x : E n) : ℝ :=
  MeasureTheory.integral ν (fun ξ => F x ξ)

noncomputable def fStar {n : ℕ} (f : E n → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def Df {n : ℕ} (f : E n → ℝ) (L : ℝ) (x1 : E n) : ℝ :=
  Real.sqrt (2 * (f x1 - fStar f) / L)

noncomputable def Gmu {n d : ℕ} (F : E n → Xi d → ℝ) (μ : ℝ)
    (x : E n) (ξ : Xi d) (u : E n) : E n :=
  ((F (x + μ • u) ξ - F x ξ) / μ) • u

noncomputable def gammaConst (n : ℕ) (L σ tildeD : ℝ) (N : ℕ) : ℝ :=
  let a : ℝ := 1 / (4 * L * Real.sqrt ((n : ℝ) + 4))
  (1 / Real.sqrt ((n : ℝ) + 4)) *
    min a (if σ = 0 then a else tildeD / (σ * Real.sqrt (N : ℝ)))

noncomputable def PRWeight (n : ℕ) (L : ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ k - 2 * L * ((n : ℝ) + 4) * (γ k) ^ 2

noncomputable def PRDenom (n : ℕ) (L : ℝ) (γ : ℕ → ℝ) (N : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 N) (fun k => PRWeight n L γ k)

noncomputable def PRProb (n : ℕ) (L : ℝ) (γ : ℕ → ℝ) (N k : ℕ) : ℝ :=
  PRWeight n L γ k / PRDenom n L γ N

noncomputable def barB (n : ℕ) (L σ DfVal tildeD : ℝ) (N : ℕ) : ℝ :=
  12 * ((n : ℝ) + 4) * L * DfVal ^ 2 / (N : ℝ) +
    4 * σ * Real.sqrt ((n : ℝ) + 4) / Real.sqrt (N : ℝ) *
      (tildeD + DfVal ^ 2 / tildeD)

noncomputable def SOf (Λ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 / Λ))

noncomputable def NhatReal (n : ℕ) (L σ DfVal tildeD ε : ℝ) : ℝ :=
  max (12 * ((n : ℝ) + 4) * (6 * L * DfVal) ^ 2 / ε)
    ((72 * L * Real.sqrt ((n : ℝ) + 4) *
      (tildeD + DfVal ^ 2 / tildeD) * σ / ε) ^ 2)

noncomputable def Nhat (n : ℕ) (L σ DfVal tildeD ε : ℝ) : ℕ :=
  Nat.ceil (NhatReal n L σ DfVal tildeD ε)

noncomputable def ThatReal (n : ℕ) (σ ε Λ : ℝ) : ℝ :=
  24 * ((n : ℝ) + 4) * ((SOf Λ : ℝ) + 1) / Λ *
    max (1 : ℝ) (6 * σ ^ 2 / ε)

noncomputable def That (n : ℕ) (σ ε Λ : ℝ) : ℕ :=
  Nat.ceil (ThatReal n σ ε Λ)

noncomputable def stdGaussian (n : ℕ) : MeasureTheory.Measure (E n) :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume
    (fun u : E n =>
      ENNReal.ofReal (Real.rpow (2 * Real.pi) (-(n : ℝ) / 2) *
        Real.exp (-(‖u‖ ^ 2) / 2)))

noncomputable def CondGaussian {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (m : MeasurableSpace Ω) (U : Ω → E n) : Prop :=
  Measurable U ∧
    ∀ φ : BoundedContinuousFunction (E n) ℝ,
      MeasureTheory.Integrable (fun ω => (φ : E n → ℝ) (U ω)) P ∧
        (∀ᵐ ω ∂P,
          MeasureTheory.condExp m P (fun ω' => (φ : E n → ℝ) (U ω')) ω =
            MeasureTheory.integral (stdGaussian n) (fun u : E n => (φ : E n → ℝ) u))

noncomputable def AssumptionA1Cond {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (m : MeasurableSpace Ω) (f : E n → ℝ)
    (G : E n → Xi d → E n) (X : Ω → E n) (Z : Ω → Xi d) (σ : ℝ) : Prop :=
  MeasureTheory.Integrable (fun ω => G (X ω) (Z ω)) P ∧
    (∀ᵐ ω ∂P,
      MeasureTheory.condExp m P (fun ω' => G (X ω') (Z ω')) ω = grad f (X ω)) ∧
    MeasureTheory.Integrable
      (fun ω => ‖G (X ω) (Z ω) - grad f (X ω)‖ ^ 2) P ∧
    (∀ᵐ ω ∂P,
      MeasureTheory.condExp m P
        (fun ω' => ‖G (X ω') (Z ω') - grad f (X ω')‖ ^ 2) ω ≤ σ ^ 2)

noncomputable def AssumptionA3Cond {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (m : MeasurableSpace Ω) (f : E n → ℝ)
    (F : E n → Xi d → ℝ) (X : Ω → E n) (Z : Ω → Xi d) : Prop :=
  MeasureTheory.Integrable (fun ω => F (X ω) (Z ω)) P ∧
    (∀ᵐ ω ∂P,
      MeasureTheory.condExp m P (fun ω' => F (X ω') (Z ω')) ω = f (X ω))

def MeasurableWrt {Ω α : Type} [MeasurableSpace α]
    (m : MeasurableSpace Ω) (X : Ω → α) : Prop :=
  @Measurable Ω α m _ X

noncomputable def rsgfIter {n d : ℕ} {Ω : Type}
    (F : E n → Xi d → ℝ) (μ : ℝ) (γ : ℕ → ℝ)
    (ξ : ℕ → Ω → Xi d) (u : ℕ → Ω → E n) (x1 : E n) :
    ℕ → Ω → E n :=
  Nat.rec (motive := fun _ => Ω → E n)
    (fun _ => x1)
    (fun k prev ω =>
      prev ω - γ (k + 1) • Gmu F μ (prev ω) (ξ (k + 1) ω) (u (k + 1) ω))

noncomputable def rsgfOutput {n d : ℕ} {Ω : Type}
    (F : E n → Xi d → ℝ) (μ : ℝ) (γ : ℕ → ℝ)
    (ξ : ℕ → Ω → Xi d) (u : ℕ → Ω → E n) (x1 : E n)
    (R : Ω → ℕ) (ω : Ω) : E n :=
  rsgfIter F μ γ ξ u x1 (R ω - 1) ω

noncomputable def gEstimate {n d : ℕ} {Ω : Type}
    (F : E n → Xi d → ℝ) (μ : ℝ) (T : ℕ)
    (ξ : ℕ → Ω → Xi d) (u : ℕ → Ω → E n) (x : E n) (ω : Ω) : E n :=
  ((T : ℝ)⁻¹) •
    Finset.sum (Finset.Icc 1 T) (fun k => Gmu F μ x (ξ k ω) (u k ω))

def PostOptSelect {n : ℕ} {Ω : Type} (S : ℕ)
    (xbar : ℕ → Ω → E n) (g : ℕ → Ω → E n) (xstar : Ω → E n) : Prop :=
  ∀ ω : Ω, ∃ s : ℕ,
    1 ≤ s ∧ s ≤ S ∧ xstar ω = xbar s ω ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ S → ‖g s ω‖ ≤ ‖g j ω‖

noncomputable def IsTwoRSGFSetup {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (F : E n → Xi d → ℝ) (G : E n → Xi d → E n)
    (ν : MeasureTheory.Measure (Xi d))
    (L σ : ℝ) (x1 : E n) (tildeD : ℝ) (S N T : ℕ) (μ : ℝ)
    (ξ : ℕ → ℕ → Ω → Xi d) (u : ℕ → ℕ → Ω → E n)
    (ξp : ℕ → Ω → Xi d) (up : ℕ → Ω → E n)
    (R : ℕ → Ω → ℕ) (xstar : Ω → E n) : Prop :=
  let f : E n → ℝ := objective F ν
  let DfVal : ℝ := Df f L x1
  let γ : ℕ → ℝ := fun _ => gammaConst n L σ tildeD N
  let xrun : ℕ → ℕ → Ω → E n := fun s k ω =>
    rsgfIter F μ γ (fun j => ξ s j) (fun j => u s j) x1 (k - 1) ω
  let xbar : ℕ → Ω → E n := fun s ω => xrun s (R s ω) ω
  let g : ℕ → Ω → E n := fun s ω => gEstimate F μ T ξp up (xbar s ω) ω
  (∀ x : E n, MeasureTheory.Integrable (fun ξ0 : Xi d => F x ξ0) ν) ∧
  (∀ x : E n, Measurable (fun ξ0 : Xi d => F x ξ0)) ∧
  (∀ x : E n, Measurable (fun ξ0 : Xi d => G x ξ0)) ∧
  (∀ᵐ ξ0 ∂ν, SmoothL (fun x : E n => F x ξ0) L) ∧
  SmoothL f L ∧
  BddBelow (Set.range f) ∧
  (0 < μ ∧
    μ ≤ DfVal / (((n : ℝ) + 4) * Real.sqrt (2 * (N : ℝ)))) ∧
  ∃ (mF : ℕ → ℕ → MeasurableSpace Ω)
    (mH : ℕ → ℕ → MeasurableSpace Ω)
    (mpF : ℕ → MeasurableSpace Ω)
    (mpH : ℕ → MeasurableSpace Ω),
    (∀ s k : ℕ, mF s k ≤ (inferInstance : MeasurableSpace Ω)) ∧
    (∀ s k : ℕ, mH s k ≤ (inferInstance : MeasurableSpace Ω)) ∧
    (∀ s k : ℕ, mF s k ≤ mH s k) ∧
    (∀ s k : ℕ, mF s k ≤ mF s (k + 1)) ∧
    (∀ k : ℕ, mpF k ≤ (inferInstance : MeasurableSpace Ω)) ∧
    (∀ k : ℕ, mpH k ≤ (inferInstance : MeasurableSpace Ω)) ∧
    (∀ k : ℕ, mpF k ≤ mpH k) ∧
    (∀ k : ℕ, mpF k ≤ mpF (k + 1)) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ S →
      MeasurableWrt (mF s 1) (R s) ∧
        Measurable (R s) ∧
        (∀ ω : Ω, 1 ≤ R s ω ∧ R s ω ≤ N) ∧
        (∀ k : ℕ, k ∈ Finset.Icc 1 N →
          (P {ω : Ω | R s ω = k}).toReal = PRProb n L γ N k)) ∧
    (∀ s k : ℕ, 1 ≤ s → s ≤ S → 1 ≤ k → k ≤ N →
      MeasurableWrt (mF s k) (xrun s k)) ∧
    (∀ s j : ℕ, 1 ≤ s → s ≤ S → 1 ≤ j →
      MeasurableWrt (mF s (j + 1)) (ξ s j) ∧
        MeasurableWrt (mF s (j + 1)) (u s j)) ∧
    (∀ s k : ℕ, 1 ≤ s → s ≤ S → 1 ≤ k → k ≤ N →
      Measurable (ξ s k) ∧ Measurable (u s k)) ∧
    (∀ s k : ℕ, 1 ≤ s → s ≤ S → 1 ≤ k → k ≤ N →
      CondGaussian P (mF s k) (u s k)) ∧
    (∀ s k : ℕ, 1 ≤ s → s ≤ S → 1 ≤ k → k ≤ N →
      ∀ᵐ ω ∂P, SmoothL (fun x : E n => F x (ξ s k ω)) L) ∧
    (∀ s k : ℕ, 1 ≤ s → s ≤ S → 1 ≤ k → k ≤ N →
      MeasurableWrt (mH s k) (u s k) ∧
        MeasurableWrt (mH s k) (fun ω => xrun s k ω + μ • u s k ω)) ∧
    (∀ s k : ℕ, 1 ≤ s → s ≤ S → 1 ≤ k → k ≤ N →
      AssumptionA1Cond P (mH s k) f G (xrun s k) (ξ s k) σ ∧
        AssumptionA3Cond P (mH s k) f F (xrun s k) (ξ s k) ∧
        AssumptionA3Cond P (mH s k) f F
          (fun ω => xrun s k ω + μ • u s k ω) (ξ s k)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ T →
      ∀ s : ℕ, 1 ≤ s → s ≤ S →
        MeasurableWrt (mpF k) (xbar s)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ T →
      Measurable (ξp k) ∧ Measurable (up k)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ T →
      CondGaussian P (mpF k) (up k)) ∧
    (∀ j : ℕ, 1 ≤ j →
      MeasurableWrt (mpF (j + 1)) (ξp j) ∧
        MeasurableWrt (mpF (j + 1)) (up j)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ T →
      ∀ᵐ ω ∂P, SmoothL (fun x : E n => F x (ξp k ω)) L) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ T →
      MeasurableWrt (mpH k) (up k) ∧
        (∀ s : ℕ, 1 ≤ s → s ≤ S →
          MeasurableWrt (mpH k) (fun ω => xbar s ω + μ • up k ω))) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ T →
      ∀ s : ℕ, 1 ≤ s → s ≤ S →
        AssumptionA1Cond P (mpH k) f G (xbar s) (ξp k) σ ∧
          AssumptionA3Cond P (mpH k) f F (xbar s) (ξp k) ∧
          AssumptionA3Cond P (mpH k) f F
            (fun ω => xbar s ω + μ • up k ω) (ξp k)) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ S → Measurable (xbar s)) ∧
    ProbabilityTheory.iIndepFun (fun i : Fin S => xbar (i.val + 1)) P ∧
    ProbabilityTheory.iIndepFun (fun i : Fin S => R (i.val + 1)) P ∧
    PostOptSelect S xbar g xstar ∧
    Measurable xstar

def claim_1 : Prop :=
  ∀ (n d : ℕ), 0 < n → 0 < d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
  ∀ (F : E n → Xi d → ℝ) (G : E n → Xi d → E n)
    (ν : MeasureTheory.Measure (Xi d)),
    MeasureTheory.IsProbabilityMeasure ν →
  ∀ (L σ : ℝ) (x1 : E n) (tildeD : ℝ) (S N T : ℕ) (μ : ℝ)
    (ξ : ℕ → ℕ → Ω → Xi d) (u : ℕ → ℕ → Ω → E n)
    (ξp : ℕ → Ω → Xi d) (up : ℕ → Ω → E n)
    (R : ℕ → Ω → ℕ) (xstar : Ω → E n),
    0 < L → 0 ≤ σ → 0 < tildeD → 0 < μ →
    1 ≤ S → 1 ≤ N → 1 ≤ T →
    IsTwoRSGFSetup P F G ν L σ x1 tildeD S N T μ ξ u ξp up R xstar →
    (let f : E n → ℝ := objective F ν
     let DfVal : ℝ := Df f L x1
     let B : ℝ := barB n L σ DfVal tildeD N
     (∀ (lam : ℝ), 0 < lam →
        (P {ω : Ω | gradNormSq f (xstar ω) ≥
          8 * L * B +
            (3 * ((n : ℝ) + 4) * L ^ 2 * DfVal ^ 2) / (2 * (N : ℝ)) +
            (24 * ((n : ℝ) + 4) * lam / (T : ℝ)) *
              (L * B +
                (((n : ℝ) + 4) * L ^ 2 * DfVal ^ 2) / (N : ℝ) + σ ^ 2)}).toReal ≤
          ((S : ℝ) + 1) / lam + ((2 : ℝ) ^ S)⁻¹) ∧
     (∀ (ε Λ : ℝ), 0 < ε → 0 < Λ → Λ < 1 →
        S = SOf Λ →
        N = Nhat n L σ DfVal tildeD ε →
        T = That n σ ε Λ →
        ((P {ω : Ω | gradNormSq f (xstar ω) ≤ ε}).toReal ≥ 1 - Λ) ∧
        (2 * S * (N + T) ≤
          2 * SOf Λ * (Nhat n L σ DfVal tildeD ε + That n σ ε Λ))))

end Audit.A3872s8
