import Mathlib
import Audit.A3613
import Audit.A3613s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s28

open Finset
open Audit.A3613
open scoped Classical

private noncomputable def indicator {V : Type} [Fintype V] : (V → Bool) ≃ Finset V where
  toFun f := univ.filter (fun v => f v = true)
  invFun S := fun v => if v ∈ S then true else false
  left_inv f := by
    funext v
    cases h : f v <;> simp only [mem_filter,mem_univ,true_and,h,Bool.false_eq_true,if_false,if_true]
  right_inv S := by
    ext v
    by_cases h : v ∈ S <;> simp only [mem_filter,mem_univ,true_and,h,if_true,if_false,Bool.false_eq_true]

private theorem memberIndicator {V : Type} [Fintype V] (a : V → Bool) (v : V) :
    v ∈ indicator a ↔ a v = true := by
  simp only [indicator,Equiv.coe_fn_mk,mem_filter,mem_univ,true_and]

private theorem readWeight {V : Type} [Fintype V] (a : V → Bool) :
    wtN a = (indicator a).card := by
  unfold wtN indicator
  change (∑ v, (a v).toNat) = (univ.filter (fun v => a v = true)).card
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro v _
  cases h : a v <;> simp only [h,Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true]


private theorem readStable {V : Type} [Fintype V] (G : SimpleGraph V) (a : V → Bool) :
    Stable G a ↔ Audit.A3613s28.independent G (indicator a) := by
  unfold Stable Apart Audit.A3613s28.independent
  simp only [memberIndicator]
  constructor
  · intro h u hu v hv huv
    exact h u v huv hu hv
  · intro h u v huv hu hv
    exact h u hu v hv huv

private theorem readReg {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    Reg G d ↔ Audit.A3613s28.regular G d := by
  unfold Reg Audit.A3613s28.regular deg
  simp only [Finset.card_filter]

private theorem readCount {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    iSize G k = Audit.A3613s28.independentCount G k := by
  unfold iSize Audit.A3613s28.independentCount
  rw [Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv indicator
  intro a
  rw [readStable G,readWeight]
  simp only [and_comm]

private theorem readComplete (d : ℕ) :
    Audit.A3613s28.completeBipartite d = completeB d := by
  ext a b
  cases a <;> cases b <;> rfl

private theorem readCopies {V : Type} (G : SimpleGraph V) (t : ℕ) :
    Audit.A3613s28.copies G t = copies t G := by
  ext a b
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3613.claim_28 ↔ Audit.A3613s28.claim_1 := by
  unfold Audit.A3613.claim_28 Audit.A3613s28.claim_1
  constructor
  · intro h V _ G d hd hr hb k
    rw [readCopies,readCopies,readComplete,← readCount,← readCount]
    exact h V G hb d hd ((readReg G d).mpr hr) k
  · intro h V _ G hb d hd hr k
    rw [readCount,readCount]
    have hh := h V G d hd ((readReg G d).mp hr) hb k
    rw [readCopies,readCopies,readComplete] at hh
    exact hh

end Sub.S3613s28
