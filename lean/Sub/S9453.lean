import Mathlib
import Audit.A9020

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9453

open Audit.A9020

theorem prove_claim_2 : claim_2 := by
  intro G _ _ hbrace
  have hzero : ∀ a : G, 0 * a = a := by
    intro a
    have h := hbrace 0 0 a
    simp only [add_zero] at h
    exact (add_left_cancel h).symm
  have hneg : ∀ a b : G, (-b) * a = a + a - b * a := by
    intro a b
    have h := hbrace b (-b) a
    rw [add_neg_cancel, hzero] at h
    rw [h]
    abel
  constructor
  · intro a
    constructor
    · intro x y
      have h := hbrace x y a
      have e : (x + y) * a = x * a + y * a - a := eq_sub_of_add_eq h
      show rho a (x + y) = rho a x + rho a y
      unfold rho
      rw [e]
      abel
    · have e : rho a = (fun z : G => z + -a) ∘ (fun x : G => x * a) := rfl
      rw [e]
      apply Function.Bijective.comp
      · exact Function.bijective_iff_has_inverse.mpr
          ⟨fun z : G => z + a, fun z => by simp, fun z => by simp⟩
      · exact (Equiv.mulRight a).bijective
  · intro a b
    funext x
    have h := hbrace (x * b) (-b) a
    rw [hneg] at h
    have e : (x * b + -b) * a = x * b * a + (a + a - b * a) - a :=
      eq_sub_of_add_eq h
    show rho a (rho b x) = rho (b * a) x
    unfold rho
    rw [e, mul_assoc]
    abel

end Sub.S9453
