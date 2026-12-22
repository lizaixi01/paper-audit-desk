import Mathlib
import Audit.A9020

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9452

open Audit.A9020

theorem prove_claim_1 : claim_1 := by
  intro G _ _ hbrace
  have hzero : ∀ a : G, a * 0 = a := by
    intro a
    have h := hbrace a 0 0
    simp only [add_zero] at h
    exact (add_left_cancel h).symm
  have hneg : ∀ a b : G, a * (-b) = a + a - a * b := by
    intro a b
    have h := hbrace a b (-b)
    rw [add_neg_cancel, hzero] at h
    rw [h]
    abel
  constructor
  · intro a
    constructor
    · intro x y
      have h := hbrace a x y
      have e : a * (x + y) = a * x + a * y - a := eq_sub_of_add_eq h
      show lam a (x + y) = lam a x + lam a y
      unfold lam
      rw [e]
      abel
    · have e : lam a = (fun z : G => z + -a) ∘ (fun x : G => a * x) := rfl
      rw [e]
      apply Function.Bijective.comp
      · exact Function.bijective_iff_has_inverse.mpr
          ⟨fun z : G => z + a, fun z => by simp, fun z => by simp⟩
      · exact (Equiv.mulLeft a).bijective
  · intro a b
    funext x
    have h := hbrace a (b * x) (-b)
    rw [hneg] at h
    have e : a * (b * x + -b) = a * (b * x) + (a + a - a * b) - a :=
      eq_sub_of_add_eq h
    show lam a (lam b x) = lam (a * b) x
    unfold lam
    rw [e, ← mul_assoc]
    abel

end Sub.S9452
