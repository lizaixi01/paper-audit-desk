import Mathlib
import Audit.A3004
import Audit.A3004s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s16

open Audit.A3004 Audit.A3004s16 Finset
universe u
private theorem rangeMap {R : Type*} (V : ℕ → R) (n : ℕ) :
    (List.finRange n).map (fun i => V i.val) = (List.range n).map V := by
  apply List.ext_getElem <;> simp

private theorem prodEq {R : Type*} [Ring R] (U : ℕ → R) (l : ℕ) :
    ordProd U 1 l = prodList (fun i => U (1+i)) l := by
  unfold prodList
  rw [rangeMap (fun i => U (1+i)) l]
  simp [ordProd,List.range'_eq_map_range,Function.comp_def]

private def Zed {R : Type*} [Ring R] (U : ℕ → R) (l : ℕ) : Prop :=
  1 - prodList U l = ((List.finRange l).map (fun j => prodBefore U j.val * (1 - U j.val))).sum

private theorem shift {R : Type*} [Ring R] (U : ℕ → R) (l : ℕ) :
    (1 - ordProd U 1 l = ∑ j ∈ Icc 1 l, ordProd U 1 (j-1) * (1 - U j)) ↔
      Zed (fun j => U (1+j)) l := by
  have inter : Icc 1 l = Ico 1 (l+1) := by ext; simp
  rw [prodEq,inter,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  unfold Zed
  let f := fun i => prodBefore (fun j => U (1+j)) i * (1 - U (1+i))
  have eq : ((List.finRange l).map (fun j => f j.val)).sum = ∑ j ∈ range l,f j := by
    rw [rangeMap,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [eq]
  simp only [prodEq, Nat.add_sub_cancel_left]
  rfl

private theorem transport {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {U : ℕ → R} {l : ℕ} (h : Zed U l) : Zed (fun i => f (U i)) l := by
  unfold Zed prodList prodBefore at *
  simpa only [map_sub,map_one,map_mul,map_list_sum,map_list_prod,List.map_map,Function.comp_def]
    using congrArg f h

theorem solution : Audit.A3004.claim_16 ↔ Audit.A3004s16.claim_1.{u} := by
  constructor
  · intro h A _ l U
    let X : ℕ → FreeAlgebra ℤ ℕ := FreeAlgebra.ι ℤ
    have z := (shift (fun j => X (j-1)) l).mp (h _ l _)
    have z' := transport (FreeAlgebra.lift ℤ U).toRingHom z
    simpa only [Nat.add_sub_cancel_left,X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      FreeAlgebra.lift_ι_apply,Zed] using z'
  · intro h R _ l U
    let e : ULift.{u} R ≃+* R := ULift.ringEquiv
    have z : Zed (fun i => e.symm (U (1+i))) l := h _ l _
    apply (shift U l).mpr
    simpa only [RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,RingEquiv.apply_symm_apply]
      using transport e.toRingHom z

end Sub.S3004s16
