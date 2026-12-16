import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s5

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

def respects {B : Type} (E : Group A) (F : Group B) (p : A → B) :=
  ∀ x y, p (E.mul x y) = F.mul (p x) (p y)

def coset (D : Group A) (I : Set A) (x y : A) := D.mul (D.inv x) y ∈ I

def quotientBrace (D C : Group A) (I : Set A) :=
  ∃ E F : Group (Quot (coset D I)), skew E F ∧
    respects D E (Quot.mk (coset D I)) ∧ respects C F (Quot.mk (coset D I))

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A), skew D C → ∀ I : Set A, ideal D C I →
    normalPart D I ∧ (∀ a, C.mul a '' I = D.mul a '' I) ∧
    (∃ E F : Group I, skew E F ∧ respects E D Subtype.val ∧ respects F C Subtype.val) ∧
    quotientBrace D C I

end Audit.A4877s5
