import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s58

noncomputable def expVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P

noncomputable def covVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expVal P X) * (Y ω - expVal P Y) ∂P

noncomputable def varVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  covVal P X X

noncomputable def corrVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  covVal P X Y / Real.sqrt (varVal P X * varVal P Y)

noncomputable def topKSubmodel {p : ℕ} (k : ℕ) (v : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i =>
    (Finset.univ.filter (fun j => |v i| < |v j| ∨ (|v i| = |v j| ∧ j < i))).card < k)

noncomputable def sisSubmodelN {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (d : ℕ) : Finset (Fin p) :=
  topKSubmodel d (X.transpose.mulVec y)

noncomputable def exampleIIICovMatrix (p : ℕ) (rho : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (fun i j =>
    if i = j then 1
    else if i.1 = 4 ∨ j.1 = 4 then 0
    else if i.1 = 3 ∨ j.1 = 3 then Real.sqrt rho
    else rho)

def isCenteredGaussianVec {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) (x : Ω → Fin p → ℝ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Measurable x ∧
  (∀ i : Fin p, MeasureTheory.MemLp (fun ω => x ω i) 2 P ∧ expVal P (fun ω => x ω i) = 0) ∧
  (∀ i j : Fin p, covVal P (fun ω => x ω i) (fun ω => x ω j) = Sigma i j) ∧
  (∀ u : Fin p → ℝ,
    let variance : ℝ := dotProduct u (Sigma.mulVec u)
    ∃ hv : 0 ≤ variance,
      MeasureTheory.Measure.map (fun ω => dotProduct u (x ω)) P =
        ProbabilityTheory.gaussianReal 0 ⟨variance, hv⟩)

def exampleIIIModel
    (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (eps : Ω → Fin n → ℝ)
    (x0 : Ω → Fin p → ℝ)
    (eps0 : Ω → ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
  6 ≤ p ∧
  Measurable X ∧ Measurable eps ∧ Measurable x0 ∧ Measurable eps0 ∧
  ProbabilityTheory.iIndepFun (fun i ω => X ω i) P ∧
  (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => X ω i) x0 P P) ∧
  ProbabilityTheory.iIndepFun (fun i ω => eps ω i) P ∧
  (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => eps ω i) eps0 P P) ∧
  ProbabilityTheory.IndepFun X eps P ∧
  ProbabilityTheory.IndepFun x0 eps0 P ∧
  isCenteredGaussianVec P x0 (exampleIIICovMatrix p (1 / 2)) ∧
  MeasureTheory.Measure.map eps0 P = ProbabilityTheory.gaussianReal 0 1

noncomputable def exampleIIIResp {p : ℕ} (hp : 6 ≤ p) (rho : ℝ)
    (x : Fin p → ℝ) (e : ℝ) : ℝ :=
  5 * x ⟨0, lt_of_lt_of_le (by decide) hp⟩ +
  5 * x ⟨1, lt_of_lt_of_le (by decide) hp⟩ +
  5 * x ⟨2, lt_of_lt_of_le (by decide) hp⟩ -
  15 * Real.sqrt rho * x ⟨3, lt_of_lt_of_le (by decide) hp⟩ +
  x ⟨4, lt_of_lt_of_le (by decide) hp⟩ + e

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (eps : Ω → Fin n → ℝ)
    (x0 : Ω → Fin p → ℝ)
    (eps0 : Ω → ℝ)
    (hn : 1 ≤ n)
    (hp : 6 ≤ p),
    exampleIIIModel Ω P n p X eps x0 eps0 →
    let rho : ℝ := 1 / 2
    let Y0 : Ω → ℝ := fun ω => exampleIIIResp hp rho (x0 ω) (eps0 ω)
    let y : Ω → Fin n → ℝ := fun ω r => exampleIIIResp hp rho (X ω r) (eps ω r)
    let idx5 : Fin p := ⟨4, lt_of_lt_of_le (by decide) hp⟩
    let X5 : Ω → ℝ := fun ω => x0 ω idx5
    ∀ k : Fin p, 5 ≤ k.1 →
      let Xk : Ω → ℝ := fun ω => x0 ω k
      |corrVal P X5 Y0| < |corrVal P Xk Y0| ∧
      ∀ d : ℕ, 1 ≤ d → d < p →
        (P {ω | idx5 ∈ sisSubmodelN (X ω) (y ω) d}).toReal <
          (P {ω | k ∈ sisSubmodelN (X ω) (y ω) d}).toReal

end Audit.A10236s58
