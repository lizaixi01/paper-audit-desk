import Mathlib
import Audit.A10265
import Audit.A10265s58

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s58

open Audit.A10265 Audit.A10265s58

def entries (n : ℕ) (s τ a : ℝ) : Prop :=
    let z := fun _ : Fin n => a
    (∀ i, -force τ s z i = gradS n s τ a) ∧
    (∀ i j, i ≠ j → crossE τ s z i j = offS n s τ a) ∧
    ∀ i, diagE τ z i = onS n τ a

theorem relabel (n : ℕ) (s τ a : ℝ) :
    entries n s τ a ↔
    ((∀ i : Fin ((n+1) - 1),
      modeGradientEntry (n+1) τ s (constantMode (n+1) a) i
        = (-(1 / τ)) * (s - a ^ ((n+1) - 1)) * a ^ ((n+1) - 2)) ∧
    (∀ i j : Fin ((n+1) - 1), i ≠ j →
      modeHessianOffDiag (n+1) τ s (constantMode (n+1) a) i j
        = (2 / τ) * a ^ (2 * (n+1) - 4) - (1 / τ) * s * a ^ ((n+1) - 3)) ∧
    (∀ i : Fin ((n+1) - 1),
      modeHessianDiag (n+1) τ s (constantMode (n+1) a) i
        = (1 / τ) * a ^ (2 * (n+1) - 4))) := by
  simp only [entries,modeGradientEntry,modeHessianOffDiag,modeHessianDiag,
    force,gradS,crossE,offS,diagE,onS,modeProduct,modeProductExcept,modeProductExceptTwo,
    constantMode,omitProd,omitBoth,Nat.add_sub_cancel,
    show n+1-2=n-1 by omega, show n+1-3=n-2 by omega,
    show 2*(n+1)-4=2*n-2 by omega]
  apply and_congr
  · refine forall_congr' fun i => ?_
    constructor <;> intro E <;> linear_combination (norm := ring!) E
  · apply and_congr
    · refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
      constructor <;> intro E <;> linear_combination (norm := ring!) E
    · refine forall_congr' fun i => ?_
      constructor <;> intro E <;> linear_combination (norm := ring!) E

theorem at_boundary (n : ℕ) (τ a : ℝ)
    (one : entries n 1 τ a) (two : entries n 2 τ a) : entries n 0 τ a := by
  obtain ⟨u,v,w⟩ := one
  obtain ⟨p,q,_⟩ := two
  refine ⟨?_,?_,w⟩
  · intro i
    specialize u i
    specialize p i
    unfold force gradS at u p ⊢
    linear_combination 2 * u - p
  · intro i j h
    specialize v i j h
    specialize q i j h
    unfold crossE offS at v q ⊢
    linear_combination 2 * v - q

theorem solution : Audit.A10265.claim_58 ↔ Audit.A10265s58.claim_1 := by
  constructor
  · intro g L τ s a hL ht hs
    cases L with
    | zero => omega
    | succ n =>
      have hn : 2 ≤ n := by omega
      apply (relabel n s τ a).mp
      rcases hs.eq_or_lt with h|h
      · subst s
        exact at_boundary n τ a (g n 1 τ a hn ht (by norm_num)) (g n 2 τ a hn ht (by norm_num))
      · exact g n s τ a hn ht h
  · intro g n s τ a hn ht hs
    exact (relabel n s τ a).mpr (g (n+1) τ s a (by omega) ht hs.le)

end Sub.S10265s58
