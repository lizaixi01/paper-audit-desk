import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s13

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

def claim_1 : Prop :=
  ∀ (A : Type) [D : Group A],
    (∀ C : Group A, skew D C → (letI := D; ∃ H : Subgroup (Hol A), regular H ∧ graph (D:=D) C H)) ∧
    (∀ H : Subgroup (Hol A), regular H →
      ∃ (p : A ≃ H) (C : Group A), letI := D; skew D C ∧ (∀ a, (p a).val.left = a) ∧
        (∀ a b, C.mul a b = D.mul a ((p a).val.right b)) ∧
        ∀ a b, p (C.mul a b) = p a * p b)

end Audit.A4877s13
