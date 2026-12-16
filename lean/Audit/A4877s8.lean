import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s8

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

abbrev Rule (X : Type) := X × X → X × X

def onFirst (r : Rule A) (p : A × A × A) :=
  let t := r (p.1,p.2.1)
  (t.1,t.2,p.2.2)

def onLast (r : Rule A) (p : A × A × A) := (p.1,r p.2)

def solutionYB (r : Rule A) :=
  Function.Bijective r ∧
  (∀ p, onFirst r (onLast r (onFirst r p)) = onLast r (onFirst r (onLast r p))) ∧
  ∀ x : A, Function.Bijective (fun y => (r (x,y)).1) ∧
    Function.Bijective (fun y => (r (y,x)).2)

def inducedR (D C : Group A) : Rule A := fun (x,y) =>
  let z := lam D C x y
  let t := C.mul x y
  let w := D.mul (D.mul (D.inv t) x) t
  (z,C.mul (C.inv z) (D.mul z w))

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A), skew D C → ∀ X : Set A,
    (∀ x ∈ X, ∀ a b, D.mul (D.mul b (lam D C a x)) (D.inv b) ∈ X) →
    ∃ r : Rule X, (∀ p, ((r p).1.val,(r p).2.val) = inducedR D C (p.1.val,p.2.val)) ∧
      solutionYB r

end Audit.A4877s8
