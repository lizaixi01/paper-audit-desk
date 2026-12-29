import Mathlib
import Audit.A3549
import Audit.A3549s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s7

open Audit.A3549
open Audit.A3549s7 (AmalgE)

variable (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (h : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E)

private def dup : RJoinE R E h ≃+* AmalgE E (fun e f u v => h e u f v) where
  toFun z := ⟨(z.1.1,z.1.2.1), by
    obtain ⟨r,e,a,b,c⟩ := z.2
    exact ⟨r,e,a,Prod.ext b c⟩⟩
  invFun z := by
    have u : z.1.2 ∈ RPlusE R E h := by
      obtain ⟨r,e,a,b⟩ := z.2
      exact ⟨r,e,a,congrArg Prod.snd b⟩
    refine ⟨(z.1.1,⟨z.1.2,u⟩),?_⟩
    obtain ⟨r,e,a,b⟩ := z.2
    exact ⟨r,e,a,congrArg Prod.fst b,congrArg Prod.snd b⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem noeth {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsNoetherianRing A ↔ IsNoetherianRing B := by
  constructor
  · intro u
    exact isNoetherianRing_of_ringEquiv _ e
  · intro u
    exact isNoetherianRing_of_ringEquiv _ e.symm

private theorem three (a b c : Prop) :
    List.TFAE [a,b,c] ↔ (a ↔ b) ∧ (b ↔ c) := by
  simp [List.tfae_cons_cons]

theorem solution : Audit.A3549.claim_7 ↔ Audit.A3549s7.claim_1 := by
  constructor
  · intro u A _ F v
    let t : ∀ e ∈ F, ∀ f ∈ F, e*f ∈ F := fun e x f y => v e f x y
    have p := u A F t
    rw [three,noeth (dup A F t)] at p
    exact p
  · intro u A _ F t
    rw [three,noeth (dup A F t)]
    exact u A F (fun e f x y => t e x f y)

end Sub.S3549s7
