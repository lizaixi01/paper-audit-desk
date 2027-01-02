import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s55

noncomputable def expVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P

noncomputable def covVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expVal P X) * (Y ω - expVal P Y) ∂P

noncomputable def topKSubmodel {p : ℕ} (k : ℕ) (v : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i =>
    (Finset.univ.filter (fun j => |v i| < |v j| ∨ (|v i| = |v j| ∧ j < i))).card < k)

noncomputable def sisSubmodelN {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (d : ℕ) : Finset (Fin p) :=
  topKSubmodel d (X.transpose.mulVec y)

noncomputable def exampleIICovMatrix (p : ℕ) (rho : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (fun i j =>
    if i = j then 1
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

def exampleIIModel
    (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (eps : Ω → Fin n → ℝ)
    (x0 : Ω → Fin p → ℝ)
    (eps0 : Ω → ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
  4 ≤ p ∧
  Measurable X ∧ Measurable eps ∧ Measurable x0 ∧ Measurable eps0 ∧
  ProbabilityTheory.iIndepFun (fun i ω => X ω i) P ∧
  (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => X ω i) x0 P P) ∧
  ProbabilityTheory.iIndepFun (fun i ω => eps ω i) P ∧
  (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => eps ω i) eps0 P P) ∧
  ProbabilityTheory.IndepFun X eps P ∧
  ProbabilityTheory.IndepFun x0 eps0 P ∧
  isCenteredGaussianVec P x0 (exampleIICovMatrix p (1 / 2)) ∧
  MeasureTheory.Measure.map eps0 P = ProbabilityTheory.gaussianReal 0 1

noncomputable def exampleIIResp {p : ℕ} (hp : 4 ≤ p) (rho : ℝ)
    (x : Fin p → ℝ) (e : ℝ) : ℝ :=
  5 * x ⟨0, lt_of_lt_of_le (by decide) hp⟩ +
  5 * x ⟨1, lt_of_lt_of_le (by decide) hp⟩ +
  5 * x ⟨2, lt_of_lt_of_le (by decide) hp⟩ -
  15 * Real.sqrt rho * x ⟨3, lt_of_lt_of_le (by decide) hp⟩ + e

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (eps : Ω → Fin n → ℝ)
    (x0 : Ω → Fin p → ℝ)
    (eps0 : Ω → ℝ)
    (hn : 1 ≤ n)
    (hp : 4 ≤ p),
    exampleIIModel Ω P n p X eps x0 eps0 →
    let rho : ℝ := 1 / 2
    let Y0 : Ω → ℝ := fun ω => exampleIIResp hp rho (x0 ω) (eps0 ω)
    let y : Ω → Fin n → ℝ := fun ω r => exampleIIResp hp rho (X ω r) (eps ω r)
    let X4 : Ω → ℝ := fun ω => x0 ω ⟨3, lt_of_lt_of_le (by decide) hp⟩
    let trueSet : Finset (Fin p) :=
      {⟨0, lt_of_lt_of_le (by decide) hp⟩, ⟨1, lt_of_lt_of_le (by decide) hp⟩,
       ⟨2, lt_of_lt_of_le (by decide) hp⟩, ⟨3, lt_of_lt_of_le (by decide) hp⟩}
    covVal P X4 Y0 = 0 ∧
    (∀ d : ℕ, d < p →
      (P {ω | trueSet ⊆ sisSubmodelN (X ω) (y ω) d}).toReal < 1)

end Audit.A10236s55
