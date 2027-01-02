import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s10

noncomputable def stdBasisVec (p : ℕ) (idx : Fin p) : Fin p → ℝ :=
  fun j => if j = idx then 1 else 0

def isOrthogonal {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Q.transpose * Q = 1

def isMoorePenrosePinv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A * B * A = A ∧
  B * A * B = B ∧
  (A * B).transpose = A * B ∧
  (B * A).transpose = B * A

def isUniformOnSphere (q : ℕ) (r : ℝ)
    (mu : MeasureTheory.Measure (Fin q → ℝ)) : Prop :=
  MeasureTheory.IsProbabilityMeasure mu ∧
  mu {x : Fin q → ℝ | (∑ i : Fin q, (x i) ^ 2) ≠ r ^ 2} = 0 ∧
  ∀ Q : Matrix (Fin q) (Fin q) ℝ, isOrthogonal Q →
    MeasureTheory.Measure.map (fun x => Q.mulVec x) mu = mu

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (n p : ℕ)
    (Z : Ω → Matrix (Fin n) (Fin p) ℝ)
    (z0 : Ω → Fin p → ℝ)
    (Zpinv : Ω → Matrix (Fin p) (Fin p) ℝ)
    (W : Ω → ℝ)
    (h1 : 1 ≤ n)
    (hp : n < p),
    MeasureTheory.IsProbabilityMeasure P →
    Measurable Z →
    Measurable z0 →
    Measurable W →
    ProbabilityTheory.iIndepFun (fun i ω => Z ω i) P →
    (∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω => Z ω i) z0 P P) →
    MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map z0 P)
      MeasureTheory.volume →
    (∀ Q : Matrix (Fin p) (Fin p) ℝ, isOrthogonal Q →
      MeasureTheory.Measure.map (fun ω => Q.mulVec (z0 ω)) P =
        MeasureTheory.Measure.map z0 P) →
    (∀ ω, isMoorePenrosePinv ((Z ω).transpose * Z ω) (Zpinv ω)) →
    ProbabilityTheory.IndepFun Z W P →
    MeasureTheory.Measure.map W P = ProbabilityTheory.gaussianReal 0 1 →
    let e1 : Fin p → ℝ := stdBasisVec p ⟨0, lt_trans Nat.zero_lt_one (lt_of_le_of_lt h1 hp)⟩
    let S : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω => Zpinv ω * ((Z ω).transpose * Z ω)
    let V : Ω → Fin p → ℝ := fun ω => (S ω).mulVec e1
    let V1 : Ω → ℝ := fun ω => V ω ⟨0, lt_trans Nat.zero_lt_one (lt_of_le_of_lt h1 hp)⟩
    let V2 : Ω → ℝ := fun ω => V ω ⟨1, lt_of_le_of_lt (Nat.succ_le_of_lt h1) hp⟩
    let Vtail : Ω → Fin (p - 1) → ℝ :=
      fun ω j => V ω ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
    (∃ kappa : ℝ → MeasureTheory.Measure (Fin (p - 1) → ℝ),
      (∀ A : Set (Fin (p - 1) → ℝ), MeasurableSet A → Measurable (fun v => kappa v A)) ∧
      MeasureTheory.Measure.map (fun ω => (V1 ω, Vtail ω)) P =
        (MeasureTheory.Measure.map V1 P).bind
          (fun v => (kappa v).map (fun t => (v, t))) ∧
      ∀ᵐ v ∂(MeasureTheory.Measure.map V1 P),
        0 ≤ v ∧ v ≤ 1 ∧ isUniformOnSphere (p - 1) (Real.sqrt (v - v ^ 2)) (kappa v)) ∧
    ∀ C : ℝ, 0 < C → ∃ c : ℝ, 1 < c ∧
      (P {ω | |V2 ω| > c * Real.sqrt (n : ℝ) * (p : ℝ)⁻¹ * |W ω|}).toReal ≤
        3 * Real.exp (-C * (n : ℝ))

end Audit.A10236s10
