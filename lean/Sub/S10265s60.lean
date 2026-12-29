import Mathlib
import Audit.A10265
import Audit.A10265s60

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s60

open Audit.A10265 Audit.A10265s60
open scoped Matrix

theorem row_form (n : ℕ) (τ s a : ℝ) :
    (claim1_hessian (n+1) τ s a *ᵥ claim1_ones (n+1) =
       claim1_lambda (n+1) τ s a • claim1_ones (n+1) ∧
     claim1_lambda (n+1) τ s a =
       claim1_h (n+1) τ a + (((n+1 : ℕ):ℝ)-2) * claim1_g (n+1) τ s a) ↔
    (blockS n s τ a *ᵥ (fun _ => 1) = eigS n s τ a • (fun _ : Fin n => (1:ℝ)) ∧
      eigS n s τ a = onS n τ a + ((n:ℝ)-1)*offS n s τ a) := by
  have hd : claim1_h (n+1) τ a = onS n τ a := by
    unfold claim1_h onS
    rw [show 2*(n+1)-4 = 2*n-2 by omega]
  have hg : claim1_g (n+1) τ s a = offS n s τ a := by
    unfold claim1_g offS
    rw [show 2*(n+1)-4 = 2*n-2 by omega,show n+1-3=n-2 by omega]
    ring
  have he : claim1_lambda (n+1) τ s a = eigS n s τ a := by
    unfold claim1_lambda eigS
    rw [show 2*(n+1)-4 = 2*n-2 by omega,show n+1-3=n-2 by omega]
    push_cast
    ring
  have hm : claim1_hessian (n+1) τ s a = blockS n s τ a := by
    ext i j
    simp only [claim1_hessian,blockS,Matrix.of_apply,hd,hg]
  rw [hm,he,hd,hg,show (((n+1 : ℕ):ℝ)-2)=(n:ℝ)-1 by push_cast;ring]
  rfl

theorem nonnegative_strength (g : Audit.A10265.claim_60)
    (n : ℕ) (τ s a : ℝ) (hn : 2 ≤ n) (ht : 0 < τ) (hs : 0 ≤ s) :
    blockS n s τ a *ᵥ (fun _ => 1) = eigS n s τ a • (fun _ : Fin n => (1:ℝ)) ∧
    eigS n s τ a = onS n τ a + ((n:ℝ)-1)*offS n s τ a := by
  rcases hs.eq_or_lt with h|h
  · subst s
    have u := g n 1 τ a hn ht (by norm_num)
    have v := g n 2 τ a hn ht (by norm_num)
    have hm : blockS n 0 τ a = (2:ℝ) • blockS n 1 τ a - blockS n 2 τ a := by
      ext i j
      simp only [blockS,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,offS]
      split <;> ring
    have hv : eigS n 0 τ a = 2 * eigS n 1 τ a - eigS n 2 τ a := by
      unfold eigS
      ring
    constructor
    · rw [hm,Matrix.sub_mulVec,Matrix.smul_mulVec,u.1,v.1,hv,sub_smul,mul_smul]
    · unfold eigS onS offS
      ring
  · exact g n s τ a hn ht h

theorem solution : Audit.A10265.claim_60 ↔ Audit.A10265s60.claim_1 := by
  constructor
  · intro g L hL τ s a ht hs
    cases L with
    | zero => omega
    | succ n =>
      refine ⟨?_,(row_form n τ s a).mpr (nonnegative_strength g n τ s a (by omega) ht hs)⟩
      intro e
      have z := congrFun e ⟨0, by omega⟩
      exact one_ne_zero (show (1:ℝ) = 0 from z)
  · intro g n s τ a hn ht hs
    exact (row_form n τ s a).mp (g (n+1) (by omega) τ s a ht hs.le).2

end Sub.S10265s60
