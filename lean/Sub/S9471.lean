import Mathlib
import Audit.A9077

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9471

open Audit.A9077

theorem paramE_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    0 ≤ paramE A := by
  unfold paramE
  positivity

theorem phi_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    phi A = ((paramV A : ℝ) - 1 + Real.sqrt (paramE A)) / 2 := by
  unfold phi paramE
  ring_nf

theorem prove_claim_12 : claim_12 := by
  intro n A _
  set E : ℝ := paramE A with hEdef
  set F : ℝ := paramF A with hFdef
  have hF_eq : F = paramE (revComp A) := rfl
  have hE : 0 ≤ E := paramE_nonneg A
  have hF : 0 ≤ F := by
    rw [hF_eq]
    exact paramE_nonneg (revComp A)
  have hu : 2 * (phi A + phi (revComp A)) - (paramV A : ℝ) -
        (paramV (revComp A) : ℝ) + 2 =
      Real.sqrt E + Real.sqrt F := by
    rw [phi_eq A, phi_eq (revComp A), ← hEdef, ← hF_eq]
    ring
  unfold polyG
  rw [hu, ← hEdef, ← hFdef]
  have hsqE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hsqF : Real.sqrt F ^ 2 = F := Real.sq_sqrt hF
  have hprod : (Real.sqrt E * Real.sqrt F) ^ 2 = E * F := by
    rw [mul_pow, hsqE, hsqF]
  show (Real.sqrt E + Real.sqrt F) ^ 2 *
        ((Real.sqrt E + Real.sqrt F) ^ 2 - 2 * (E + F)) + (E - F) ^ 2 = 0
  linear_combination
    (Real.sqrt E ^ 2 + Real.sqrt F ^ 2 + 4 * Real.sqrt E * Real.sqrt F - E - F) *
      (hsqE + hsqF) + 4 * hprod

end Sub.S9471
