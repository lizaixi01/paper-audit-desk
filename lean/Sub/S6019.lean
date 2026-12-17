import Mathlib.Algebra.Group.Basic
import Audit.A4877

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6019

open Audit.A4877

universe u

variable {A : Type u} [Group A]

theorem prove_claim_1 : Audit.A4877.claim_1 := by
  intro A _ B
  exact ⟨prove_sub_1 A B, prove_sub_2 A B, prove_sub_3 A B⟩

theorem prove_claim_2 : Audit.A4877.claim_2 := by
  intro A _ C
  exact ⟨cond2_of_brace C, cond3_of_cond2 C, brace_of_cond3 C⟩

theorem prove_claim_3 : Audit.A4877.claim_3 := by
  intro A _ B
  exact ⟨prove_sub_4 A B, fun a b c => lamG_comp_of_brace B a b c⟩

theorem prove_claim_4 : Audit.A4877.claim_4 := by
  constructor
  · intro G _ A _ K
    exact ⟨braceOfCocycle K, braceOfCocycle_isBrace K, fun a b => rfl⟩
  · intro A _ B
    letI : Group (OpCarrier A) := opGroup B.toCircGroup
    refine ⟨braceOneCocycle B, rfl, rfl, ?_⟩
    intro g x
    rfl

theorem sub_isGroupOn (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    IsGroupOn (subMul B hI) ⟨(1 : A), ideal_one B hI⟩ (subInv B hI) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q r
    exact Subtype.ext (mul_assoc p.1 q.1 r.1)
  · intro p
    exact Subtype.ext (one_mul p.1)
  · intro p
    exact Subtype.ext (mul_one p.1)
  · intro p
    exact Subtype.ext (inv_mul_cancel p.1)
  · intro p
    exact Subtype.ext (mul_inv_cancel p.1)

theorem quot_isGroupOn (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    IsGroupOn (qmul B hI) (Quotient.mk (idealSetoid B I hI) (1 : A)) (qinv B hI) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        induction z using Quotient.ind with
        | _ c =>
          rw [qmul_mk, qmul_mk, qmul_mk, qmul_mk, mul_assoc]
  · intro x
    induction x using Quotient.ind with
    | _ a =>
      rw [qmul_mk, one_mul]
  · intro x
    induction x using Quotient.ind with
    | _ a =>
      rw [qmul_mk, mul_one]
  · intro x
    induction x using Quotient.ind with
    | _ a =>
      rw [qinv_mk, qmul_mk, inv_mul_cancel]
  · intro x
    induction x using Quotient.ind with
    | _ a =>
      rw [qinv_mk, qmul_mk, mul_inv_cancel]

theorem prove_claim_6 : Audit.A4877.claim_6 :=
  fun A _ B => ⟨soc_ideal B, fun x hx b => soc_center B hx b⟩

theorem prove_claim_7 : Audit.A4877.claim_7 := by
  intro A _ B
  exact ⟨⟨rho_inj B, rho_surj B⟩, sigma_bij B, tau_bij B, ybe B, rho_invol_iff B⟩

end Sub.S6019
