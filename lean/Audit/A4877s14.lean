import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s14

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

abbrev Hol (X : Type) [Group X] := X ⋊[MonoidHom.id (MulAut X)] MulAut X

def regular [Group A] (H : Subgroup (Hol A)) :=
  ∀ a : A, ∃! z : H, z.val.left * z.val.right a = 1

def graph [D : Group A] (C : Group A) (H : Subgroup (@Hol A D)) :=
  letI := D
  ∀ z : Hol A, z ∈ H ↔ ∀ b, z.right b = lam D C z.left b

def conjugate [Group A] (H K : Subgroup (Hol A)) :=
  ∃ f : MulAut A, ∀ z : Hol A,
    let t : Hol A := ⟨1,f⟩
    z ∈ H ↔ t*z*t⁻¹ ∈ K

def claim_1 : Prop :=
  ∀ (A : Type) [D : Group A],
    ∃ p : {C : Group A // skew D C} ≃ {H : Subgroup (Hol A) // regular H},
      (∀ C, graph (D:=D) C.val (p C).val) ∧
      ∀ C F, (∃ f : MulAut A, ∀ a b, f (C.val.mul a b) = F.val.mul (f a) (f b)) ↔
        conjugate (p C).val (p F).val

end Audit.A4877s14
