import Mathlib.Algebra.Group.Basic
import Audit.A4877

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6217

open Audit.A4877

universe u

variable {A : Type u} [Group A]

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

theorem prove_claim_5 : Audit.A4877.claim_5 := by
  intro A _ B I hI
  dsimp only
  let hS : IdealStrong B I := isIdealStrong B hI
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← oone_eq_one_of_brace B.toCircGroup B.compat]
    exact hI.1.1
  · exact fun x y hx hy => ideal_mul B hS hx hy
  · exact fun x hx => ideal_inv B hS hx
  · exact fun a x hx => hS.2.2.2.2.1 a x hx
  · intro a
    exact ⟨fun x hx => ideal_omul_mem_coset B hS hx,
           fun x hx => ideal_mul_mem_coset B hS hx⟩
  · exact ⟨sub_isGroupOn B hS, subCG_brace B hS⟩
  · exact ⟨quot_isGroupOn B hS, quotCG_brace B hS⟩

theorem prove_claim_12 : Audit.A4877.claim_12 := by
  intro A _ H
  exact ⟨pi2_injective H, pi2_surjective H⟩

theorem prove_claim_13 : Audit.A4877.claim_13 := by
  constructor
  · intro A _ B
    refine ⟨{ carrier := lamSet B
              one_mem := lamSet_one B
              mul_mem := fun p q hp hq => lamSet_mul B hp hq
              inv_mem := fun p hp => lamSet_inv B hp
              regular := lamSet_regular B }, rfl⟩
  · intro A _ H
    refine ⟨sbOfHol H, ?_, ?_, ?_, ?_⟩
    · intro a b
      rfl
    · intro a
      exact secFn_pi H a
    · constructor
      · intro a b h
        have h1 := congrArg (fun q : {p : Hol A // p ∈ H.carrier} => q.1.a) h
        change (secFn H a).a = (secFn H b).a at h1
        rw [secFn_pi H a, secFn_pi H b] at h1
        exact h1
      · intro q
        refine ⟨q.1.a, ?_⟩
        apply pi2_injective H
        show (secFn H q.1.a).a = q.1.a
        rw [secFn_pi H q.1.a]
    · intro a b
      let B : SkewLeftBrace A := sbOfHol H
      have hmul : holMul (secFn H a) (secFn H b) ∈ H.carrier :=
        H.mul_mem (secFn H a) (secFn H b) (secFn_mem H a) (secFn_mem H b)
      have hpa : (holMul (secFn H a) (secFn H b)).a = B.omul a b := by
        show (secFn H a).a * (secFn H a).f.toFun (secFn H b).a = B.omul a b
        rw [secFn_pi H a, secFn_pi H b]
        rfl
      have heq : (⟨holMul (secFn H a) (secFn H b), hmul⟩ : {p : Hol A // p ∈ H.carrier})
          = ⟨secFn H (B.omul a b), secFn_mem H _⟩ := by
        apply pi2_injective H
        show (holMul (secFn H a) (secFn H b)).a = (secFn H (B.omul a b)).a
        rw [hpa, secFn_pi H]
      exact (congrArg Subtype.val heq).symm

theorem prove_claim_14 : Audit.A4877.claim_14 := by
  refine ⟨fun A _ B => cc_lamH_omul B,
    fun A _ H => lamSet_sbOfHol H,
    fun A _ C C' hC hC' φ hiso => conjHol_lamHol hC hC' φ hiso, ?_⟩
  intro A _ C C' hC hC' φ h a b
  let B : SkewLeftBrace A := mkBrace C hC
  let B' : SkewLeftBrace A := mkBrace C' hC'
  have hfun : (conjHol φ (lamHol B a)).f.toFun (φ.toFun b)
      = (lamHol B' (φ.toFun a)).f.toFun (φ.toFun b) := by
    rw [h a]
  rw [conjHol_toFun] at hfun
  have hlam : φ.toFun (lamG C a b) = lamG C' (φ.toFun a) (φ.toFun b) := by
    simpa [B, B', lamHol, lamAut, mkBrace, φ.left_inv] using hfun
  unfold lamG at hlam
  rw [φ.map_mul, gautMapInv] at hlam
  exact mul_left_cancel hlam

end Sub.S6217
