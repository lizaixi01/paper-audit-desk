import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s12

variable {A : Type}

abbrev Hol (X : Type) [Group X] := X ⋊[MonoidHom.id (MulAut X)] MulAut X

def regular [Group A] (H : Subgroup (Hol A)) :=
  ∀ a : A, ∃! z : H, z.val.left * z.val.right a = 1

def claim_1 : Prop :=
  ∀ (A : Type) [Group A] (H : Subgroup (Hol A)), regular H →
    Function.Bijective (fun z : H => z.val.left)

end Audit.A4877s12
