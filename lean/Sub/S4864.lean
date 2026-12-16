import Mathlib.Algebra.Group.Basic
import Audit.A4010

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4864

open Audit.A4010

theorem prove_claim_1 : Audit.A4010.claim_1 := by
  intro A _ B
  exact ⟨prove_sub_1 A B, prove_sub_2 A B, prove_sub_3 A B⟩

theorem prove_claim_2 : Audit.A4010.claim_2 := by
  intro A _ C
  exact ⟨cond2_of_brace C, cond3_of_cond2 C, brace_of_cond3 C⟩

theorem prove_claim_3 : Audit.A4010.claim_3 := by
  intro A _ B
  exact ⟨prove_sub_4 A B, fun a b c => lamG_comp_of_brace B a b c⟩

theorem prove_claim_4 : Audit.A4010.claim_4 := by
  constructor
  · intro G _ A _ K
    exact ⟨braceOfCocycle K, braceOfCocycle_isBrace K, fun a b => rfl⟩
  · intro A _ B
    letI : Group (OpCarrier A) := opGroup B.toCircGroup
    refine ⟨braceOneCocycle B, rfl, rfl, ?_⟩
    intro g x
    rfl

theorem prove_claim_6 : Audit.A4010.claim_6 :=
  fun A _ B => ⟨soc_ideal B, fun x hx b => soc_center B hx b⟩

theorem prove_claim_12 : Audit.A4010.claim_12 := by
  intro A _ H
  exact ⟨pi2_injective H, pi2_surjective H⟩

theorem prove_claim_14 : Audit.A4010.claim_14 := by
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

end Sub.S4864
