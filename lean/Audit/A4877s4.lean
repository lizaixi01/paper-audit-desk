import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s4

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

def claim_1 : Prop :=
  ∀ (A : Type) [D : Group A],
    (∀ (G : Type) [Group G] (f : G →* MulAut A) (p : G ≃ A),
      (∀ g h, p (g*h) = p g * f g (p h)) →
      ∃ C : Group A, skew D C ∧ ∀ g h, C.mul (p g) (p h) = p (g*h)) ∧
    (∀ C : Group A, skew D C →
      letI := D
      ∃ f : A → MulAut A, (∀ a b, f a b = lam D C a b) ∧
        (∀ a b, f (C.mul a b) = f a * f b) ∧
        ∀ a b, id (C.mul a b) = id a * f a (id b))

end Audit.A4877s4
