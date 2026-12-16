import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s15

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

def unlam (D C : Group A) (a b : A) := C.mul (C.inv a) (D.mul a b)

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A), (∀ x y, D.mul x y = D.mul y x) → skew D C →
    ((∀ a b c, D.mul (C.mul (D.mul a b) c) c = D.mul (C.mul a c) (C.mul b c)) ↔
     ∀ a b c, C.mul (C.mul b c) (unlam D C (C.mul (C.mul a b) c) c) =
       C.mul c (unlam D C (C.mul a c) (C.mul (lam D C a b) c)))

end Audit.A4877s15
