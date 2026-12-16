import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s11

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

def relations (r : Rule A) : Set (FreeGroup A) :=
  {g | ∃ x y, g = FreeGroup.of x * FreeGroup.of y *
    (FreeGroup.of (r (x,y)).1 * FreeGroup.of (r (x,y)).2)⁻¹}

abbrev Env (r : Rule A) := PresentedGroup (relations r)

def generator (r : Rule A) (x : A) : Env r := PresentedGroup.of x

def inducedR (D C : Group A) : Rule A := fun (x,y) =>
  let z := lam D C x y
  let t := C.mul x y
  let w := D.mul (D.mul (D.inv t) x) t
  (z,C.mul (C.inv z) (D.mul z w))

def carries {Y : Type} (r : Rule A) (s : Rule Y) (f : A → Y) : Prop :=
  ∀ x y, s (f x,f y) = (f (r (x,y)).1, f (r (x,y)).2)

abbrev circGroup (r : Rule A) : Group (Env r) := inferInstance

def extendsR (r : Rule A) (D : Group (Env r)) :=
  skew D (circGroup r) ∧
    carries r (inducedR D (circGroup r)) (generator r)

def soc (D C : Group A) : Set A :=
  {a | ∀ b, C.mul a b = D.mul a b ∧ D.mul b (C.mul b a) = D.mul (C.mul b a) b}

def respects {B : Type} (E : Group A) (F : Group B) (p : A → B) :=
  ∀ x y, p (E.mul x y) = F.mul (p x) (p y)

def coset (D : Group A) (I : Set A) (x y : A) := D.mul (D.inv x) y ∈ I

def quotientBrace (D C : Group A) (I : Set A) :=
  ∃ E F : Group (Quot (coset D I)), skew E F ∧
    respects D E (Quot.mk (coset D I)) ∧ respects C F (Quot.mk (coset D I))

def claim_1 : Prop :=
  ∀ (X : Type) [Finite X] (r : Rule X), solutionYB r →
    ∀ D : Group (Env r), extendsR r D →
      let C := (circGroup r)
      let I := soc D C
      Finite (Quot (coset D I)) ∧ quotientBrace D C I

end Audit.A4877s11
