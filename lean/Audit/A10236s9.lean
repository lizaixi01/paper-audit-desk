import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s9

def isMoorePenrose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  A * B * A = A ∧
  B * A * B = B ∧
  Matrix.transpose (A * B) = A * B ∧
  Matrix.transpose (B * A) = B * A

noncomputable def moorePenrose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Classical.epsilon (fun B : Matrix (Fin n) (Fin m) ℝ =>
    isMoorePenrose A B)

noncomputable def Smat (n p : ℕ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  moorePenrose (Matrix.transpose Z * Z) * (Matrix.transpose Z * Z)

def unitE1 (p : ℕ) : Fin p → ℝ :=
  fun i => if i.val = 0 then 1 else 0

def innerSUnit (p : ℕ)
    (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin p,
    (∑ j : Fin p, A i j * unitE1 p j) * unitE1 p i

def IsOrthogonal (p : ℕ)
    (Q : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Matrix.transpose Q * Q = 1 ∧ Q * Matrix.transpose Q = 1

def orthAct (p : ℕ)
    (Q : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => ∑ j : Fin p, Q i j * v j

def HasContinuousSphericalLaw (p : ℕ)
    (ν : MeasureTheory.Measure (Fin p → ℝ)) : Prop :=
  (∀ v : Fin p → ℝ, ν {v} = 0) ∧
  (∀ Q : Matrix (Fin p) (Fin p) ℝ,
    IsOrthogonal p Q →
      MeasureTheory.Measure.map (orthAct p Q) ν = ν) ∧
  (∀ i : Fin p,
    MeasureTheory.Integrable (fun v : Fin p → ℝ => v i) ν) ∧
  (∀ i j : Fin p,
    MeasureTheory.Integrable (fun v : Fin p → ℝ => v i * v j) ν) ∧
  (∀ i : Fin p,
    (∫ v : (Fin p → ℝ), v i ∂ν) = 0) ∧
  (∀ i j : Fin p,
    (∫ v : (Fin p → ℝ), v i * v j ∂ν) =
      if i = j then (1 : ℝ) else 0)

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → n < p →
    ∀ (ν : MeasureTheory.Measure (Fin p → ℝ)),
      MeasureTheory.IsProbabilityMeasure ν →
      HasContinuousSphericalLaw p ν →
      ∀ (C : ℝ), 0 < C →
        ∃ c1 c2 : ℝ,
          0 < c1 ∧ c1 < 1 ∧ 1 < c2 ∧
            MeasureTheory.Measure.pi (fun _ : Fin n => ν)
              {Z : Matrix (Fin n) (Fin p) ℝ |
                let a := innerSUnit p (Smat n p Z);
                a < c1 * ((n : ℝ) / (p : ℝ)) ∨
                  c2 * ((n : ℝ) / (p : ℝ)) < a} ≤
              ENNReal.ofReal (4 * Real.exp (-(C * (n : ℝ))))

end Audit.A10236s9
