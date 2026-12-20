import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6764s2

open Matrix

def projectionOfRank (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ Matrix.trace P = n

noncomputable def frob (m : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (P i j)^2)

noncomputable def centered (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) :=
  P - ((n : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ)

def symmetricTraceZero (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {P | P.transpose = P ∧ Matrix.trace P = 0}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ
    change P.transpose = P ∧ Matrix.trace P = 0 at hP
    change Q.transpose = Q ∧ Matrix.trace Q = 0 at hQ
    exact ⟨by rw [Matrix.transpose_add, hP.1, hQ.1],
      by rw [Matrix.trace_add,hP.2,hQ.2,add_zero]⟩
  smul_mem' := by
    intro a P hP
    change P.transpose = P ∧ Matrix.trace P = 0 at hP
    exact ⟨by rw [Matrix.transpose_smul,hP.1],
      by rw [Matrix.trace_smul,hP.2,smul_zero]⟩

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < n → n ≤ m →
    ∀ P : Matrix (Fin m) (Fin m) ℝ, projectionOfRank m n P →
      centered m n P ∈ symmetricTraceZero m ∧
      Module.finrank ℝ (symmetricTraceZero m) = (m+1).choose 2 - 1 ∧
      frob m (centered m n P) = Real.sqrt ((n : ℝ) * ((m : ℝ)-n) / n) ∧
      ∀ Q : Matrix (Fin m) (Fin m) ℝ, projectionOfRank m n Q →
        (centered m n P = centered m n Q → P = Q) ∧
        Real.sqrt ((n : ℝ) - Matrix.trace (P*Q)) = (Real.sqrt 2)⁻¹ * frob m (P-Q)

end Audit.A6764s2
