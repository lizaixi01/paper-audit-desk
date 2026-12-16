import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s1

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A), skew D C →
    D.one = C.one ∧
    (∀ a b c, C.mul a (D.mul (D.inv b) c) =
      D.mul (D.mul a (D.inv (C.mul a b))) (C.mul a c)) ∧
    ∀ a b c, C.mul a (D.mul b (D.inv c)) =
      D.mul (D.mul (C.mul a b) (D.inv (C.mul a c))) a

end Audit.A4877s1
