import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s6

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

def normalPart (M : Group A) (I : Set A) :=
  M.one ∈ I ∧ (∀ x ∈ I, M.inv x ∈ I) ∧ (∀ x ∈ I, ∀ y ∈ I, M.mul x y ∈ I) ∧
  ∀ a, ∀ x ∈ I, M.mul (M.mul a x) (M.inv a) ∈ I

def ideal (D C : Group A) (I : Set A) :=
  normalPart C I ∧ (∀ a, (fun b => D.mul b a) '' I = D.mul a '' I) ∧
  ∀ a, Set.MapsTo (lam D C a) I I

def soc (D C : Group A) : Set A :=
  {a | ∀ b, C.mul a b = D.mul a b ∧ D.mul b (C.mul b a) = D.mul (C.mul b a) b}

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A), skew D C →
    ideal D C (soc D C) ∧ ∀ a ∈ soc D C, ∀ b, D.mul a b = D.mul b a

end Audit.A4877s6
