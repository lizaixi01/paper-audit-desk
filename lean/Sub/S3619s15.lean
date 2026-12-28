import Mathlib
import Audit.A3619
import Audit.A3619s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s15

open Audit.A3619 Audit.A3619s15

private theorem powR (x y : ℝ) : Real.rpow x y = x ^ y := rfl

private theorem edges {m} (a : ℕ → Fin m → Fin m → ℝ) : infEdge a = ccEInfinity a := by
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
    transMat a k s = ccTransition a s k := by
  induction k, h using Nat.le_induction with
  | base =>
    have aux : transMat a s s = weightMat a s := by
      cases s <;> simp [transMat]
    rw [aux]
    simp only [ccTransition,Nat.sub_self]
    rfl
  | succ k h ih =>
    rw [transMat,ite_eq_right (by omega),ih]
    have eq : k+1-s = k-s+1 := by omega
    unfold ccTransition
    rw [eq]
    simp only [Nat.rec_add_one, Nat.add_sub_of_le h]
    rfl

theorem solution : Audit.A3619.claim_15 ↔ Audit.A3619s15.claim_1 := by
  constructor
  · rintro H m hm a η B ⟨p,t,d,e⟩ ⟨nn,r,c⟩ g ⟨pos,b⟩ s k h i j
    specialize H m hm a η B p t d e nn r c (by rw [edges]; exact g) pos
      (by rw [edges]; exact b) s k h i j
    rw [mat a h] at H
    simpa only [powR,ccBzero,Real.rpow_neg p.le,Real.rpow_natCast,Nat.cast_sub h,
      zpow_neg,zpow_natCast] using H
  · intro H m hm a η B p t d e nn r c g pos b s k h i j
    rw [edges] at g b
    specialize H m hm a η B ⟨p,t,d,e⟩ ⟨nn,r,c⟩ g ⟨pos,b⟩ s k h i j
    rw [mat a h]
    simpa only [powR,ccBzero,Real.rpow_neg p.le,Real.rpow_natCast,Nat.cast_sub h,
      zpow_neg,zpow_natCast] using H

end Sub.S3619s15
