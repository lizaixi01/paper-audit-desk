import Mathlib.Data.Set.Basic
import Audit.A4985
import Audit.A4985s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5041

open Audit.A4985

theorem align {X : Type} {P : Bin X} (s : ∀ x y, P x y = P y x)
    (A B C : Set X) : alt P A B C ↔
    ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C,
      P x (P y z) = P (P x y) z ∧ P (P x y) z = P y (P x z) := by
  constructor
  · intro h x i y j z k
    have t := h x i y j z k
    refine ⟨(s _ _).trans t.1.symm, t.2.trans ?_⟩
    rw [s z x, s (P x z) y]
  · intro h x i y j z k
    have t := h x i y j z k
    refine ⟨t.1.symm.trans (s _ _), t.2.trans ?_⟩
    rw [s x z, s y (P z x)]

theorem solution : Audit.A4985.claim_2 ↔ Audit.A4985s2.claim_1 := by
  constructor
  · intro h X _ n A P s
    have p := h X n A P s
    constructor
    · intro u
      have t := p.mp (fun x i y j z k => u x y z i j k)
      exact ⟨fun i j k a b => (align s _ _ _).mp (t.1 i j k a b), t.2⟩
    · intro u x y z i j k
      exact p.mpr ⟨fun a b c l r => (align s _ _ _).mpr (u.1 a b c l r), u.2⟩ x i y j z k
  · intro h X _ n A P s
    have p := h X n A P s
    constructor
    · intro u
      have t := p.mp (fun x y z i j k => u x i y j z k)
      exact ⟨fun i j k a b => (align s _ _ _).mpr (t.1 i j k a b), t.2⟩
    · intro u x i y j z k
      exact p.mpr ⟨fun a b c l r => (align s _ _ _).mp (u.1 a b c l r), u.2⟩ x y z i j k

end Sub.S5041
