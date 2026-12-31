import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10885s22

def claimSelfAdjoint {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, A i j = star (A j i)

def claimQuadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (x i) * ∑ j : Fin d, A i j * x j

def claimPSD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  claimSelfAdjoint A ∧ ∀ x : Fin d → ℂ, 0 ≤ Complex.re (claimQuadratic A x)

def claimPSDLE {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  claimPSD (B - A)

def claimEigenvalueReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) : Prop :=
  ∃ v : Fin d → ℂ, v ≠ 0 ∧
    ∀ i : Fin d, (∑ j : Fin d, A i j * v j) = (r : ℂ) * v i

noncomputable def claimLambdaMax {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r : ℝ | claimEigenvalueReal A r}

noncomputable def claimExp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n

def claimMatrixIntegrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, MeasureTheory.Integrable (fun ω => X ω i j) μ

noncomputable def claimExpect {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => MeasureTheory.integral μ (fun ω => X ω i j)

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d →
  ∀ (Ω : Type) (inst : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (X : Ω → Matrix (Fin d) (Fin d) ℂ),
      (∀ ω, claimSelfAdjoint (X ω)) →
      claimMatrixIntegrable μ X →
      claimMatrixIntegrable μ (fun ω => (X ω) ^ 2) →
      claimExpect μ X = 0 →
      (∀ᵐ ω ∂μ, claimLambdaMax (X ω) ≤ 1) →
      ∀ θ : ℝ, 0 < θ →
        claimPSDLE
          (claimExpect μ (fun ω => claimExp ((θ : ℂ) • X ω)))
          (claimExp (((Real.exp θ - θ - 1 : ℝ) : ℂ) •
            claimExpect μ (fun ω => (X ω) ^ 2)))

end Audit.A10885s22
