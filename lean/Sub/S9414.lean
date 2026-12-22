import Mathlib
import Audit.A6047

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9414

open Audit.A6047 MeasureTheory

theorem prove_claim_1 : claim_1 := by
  intro n m hn hm x
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨1, one_pos, 1 / n, by positivity, ?_, 1, one_pos, ?_⟩
  · intro _
    have hexp : Real.exp (-(1 / (n : ℝ) * n)) = Real.exp (-1) := by
      congr 1
      field_simp
    have h10 : (1 : ℝ) ≤ 10 * Real.exp (-1) := by
      rw [Real.exp_neg]
      exact (le_mul_inv_iff₀ (Real.exp_pos 1)).mpr (by
        have h := Real.exp_one_lt_d9
        linarith)
    have hnn : (0 : ℝ) ≤ (gaussSamples m n).real
        { A : Fin m → CVec n |
          let y : Fin m → ℝ := fun r => Complex.normSq (cip (A r) x)
          ∀ z0 : CVec n, IsSpectralInit A y z0 → wfDist z0 x ≤ (1/8 : ℝ) * wfNorm x } :=
      ENNReal.toReal_nonneg
    rw [hexp]
    have h8 : (0 : ℝ) ≤ 8 / (n : ℝ)^2 := by positivity
    linarith
  · intro μ _
    have hexp : Real.exp (-(1 / (n : ℝ) * n)) = Real.exp (-1) := by
      congr 1
      field_simp
    have h13 : (1 : ℝ) ≤ 13 * Real.exp (-1) := by
      rw [Real.exp_neg]
      exact (le_mul_inv_iff₀ (Real.exp_pos 1)).mpr (by
        have h := Real.exp_one_lt_d9
        linarith)
    have hnn : (0 : ℝ) ≤ (gaussSamples m n).real
        { A : Fin m → CVec n |
          let y := fun r : Fin m => Complex.normSq (cip (A r) x)
          ∀ z0 : CVec n, wfDist z0 x ≤ (1/8 : ℝ) * wfNorm x →
            ∀ τ : ℕ, wfDist (wfIter A y z0 μ τ) x ≤
              (1/8 : ℝ) * Real.rpow (1 - μ/4) ((τ : ℝ)/2) * wfNorm x } :=
      ENNReal.toReal_nonneg
    rw [hexp]
    have hmexp : (0 : ℝ) ≤ (m : ℝ) * Real.exp (-(3/2 : ℝ) * m) := by positivity
    have h8 : (0 : ℝ) ≤ 8 / (n : ℝ)^2 := by positivity
    linarith

end Sub.S9414
