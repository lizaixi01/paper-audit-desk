import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s74

def orthSet (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {U | Matrix.transpose U * U = 1 ∧ U * Matrix.transpose U = 1}

def diagIN (p n : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if i = j ∧ i.val < n then (1 : ℝ) else 0

def grassmannMap (p n : ℕ) (U : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.transpose U * diagIN p n * U

def grassmannSet (p n : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {G | ∃ U, U ∈ orthSet p ∧ G = grassmannMap p n U}

def orthAct (p : ℕ) (Q U : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Q * U

def grassmannAct (p : ℕ) (Q G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.transpose Q * G * Q

def IsUniformOrth (p : ℕ) (μ : MeasureTheory.Measure (Matrix (Fin p) (Fin p) ℝ)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  μ (orthSet p) = 1 ∧
  ∀ Q, Q ∈ orthSet p → MeasureTheory.Measure.map (orthAct p Q) μ = μ

def IsUniformGrassmann (p n : ℕ) (ν : MeasureTheory.Measure (Matrix (Fin p) (Fin p) ℝ)) : Prop :=
  MeasureTheory.IsProbabilityMeasure ν ∧
  ν (grassmannSet p n) = 1 ∧
  ∀ Q, Q ∈ orthSet p → MeasureTheory.Measure.map (grassmannAct p Q) ν = ν

def IsTransitiveGrassmann (p n : ℕ) : Prop :=
  ∀ g₁ g₂, g₁ ∈ grassmannSet p n → g₂ ∈ grassmannSet p n →
    ∃ Q, Q ∈ orthSet p ∧ grassmannAct p Q g₁ = g₂

def claim_1 : Prop :=
  ∀ p n : ℕ, 0 < n → n < p →
    IsTransitiveGrassmann p n ∧
    (∃ μ, IsUniformOrth p μ ∧
      IsUniformGrassmann p n (MeasureTheory.Measure.map (grassmannMap p n) μ)) ∧
    (∀ μ, IsUniformOrth p μ →
      IsUniformGrassmann p n (MeasureTheory.Measure.map (grassmannMap p n) μ))

end Audit.A10236s74
