import Mathlib
import Audit.A3619
import Audit.A3619s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s16

open Audit.A3619 Audit.A3619s16

private def flipW {m} (a : ℕ → Fin m → Fin m → ℝ) : Fin m → Fin m → ℕ → ℝ :=
  fun i j k => a k i j

private theorem edges {m} (a : ℕ → Fin m → Fin m → ℝ) :
    infEdge a = edgeInfinitelyOften (flipW a) := by
  funext j i
  apply propext
  constructor
  · intro h N
    obtain ⟨k,hk,hN⟩ := h.exists_gt N
    exact ⟨k,hN.le,hk⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨k,hN,hk⟩ := h (N+1)
    exact ⟨k,hk,hN⟩

private theorem mat {m} (a : ℕ → Fin m → Fin m → ℝ) {s k : ℕ} (h : s ≤ k) :
    transMat a k s = phiMatrix (flipW a) k s := by
  induction k, h using Nat.le_induction with
  | base =>
    have aux : transMat a s s = weightMat a s := by
      cases s <;> simp [transMat]
    rw [aux]
    simp only [phiMatrix,le_refl,ite_true,Nat.sub_self,List.range_zero,List.foldl_nil]
    rfl
  | succ k h ih =>
    rw [transMat,ite_eq_right (by omega),ih]
    have eq : k+1-s = k-s+1 := by omega
    simp only [phiMatrix,h,Nat.le_succ_of_le h,ite_true,eq,List.range_succ,
      List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.add_sub_of_le h]
    rfl

theorem solution : Audit.A3619.claim_16 ↔ Audit.A3619s16.claim_1 := by
  constructor
  · rintro H m hm b η B ⟨p,t,d,e⟩ w g ⟨pos,bb⟩
    let a := fun (k : ℕ) i j => b i j k
    obtain ⟨φ,nn,sum,est⟩ := H m hm a η B p t (fun k i => d i k)
      (fun k i j => e i j k) (fun k i => (w i k).1) (fun k i => (w i k).2)
      (by rw [edges]; exact g) pos (by rw [edges]; exact bb)
    refine ⟨φ,fun s => ⟨nn s,sum s⟩,?_⟩
    intro s k h i j
    specialize est s k h i j
    rw [mat a h,show flipW a = b from rfl] at est
    simpa only [bZero,Nat.cast_sub h,zpow_neg,zpow_natCast] using est
  · intro H m hm a η B p t d e nn r g pos bb
    rw [edges] at g bb
    obtain ⟨φ,w,est⟩ := H m hm (flipW a) η B
      ⟨p,t,fun i k => d k i,fun i j k => e k i j⟩
      (fun i k => ⟨nn k i,r k i⟩) g ⟨pos,bb⟩
    refine ⟨φ,fun s => (w s).1,fun s => (w s).2,?_⟩
    intro s k h i j
    rw [mat a h]
    simpa only [bZero,Nat.cast_sub h,zpow_neg,zpow_natCast] using est s k h i j

end Sub.S3619s16
