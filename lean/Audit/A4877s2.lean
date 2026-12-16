import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s2

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A),
    (skew D C ↔ ∀ a b c, lam D C (C.mul a b) c = lam D C a (lam D C b c)) ∧
    (skew D C ↔ ∀ a b c, lam D C a (D.mul b c) = D.mul (lam D C a b) (lam D C a c))

end Audit.A4877s2
