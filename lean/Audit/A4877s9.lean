import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4877s9

variable {A : Type}

def skew (D C : Group A) : Prop :=
  ∀ a b c, C.mul a (D.mul b c) = D.mul (D.mul (C.mul a b) (D.inv a)) (C.mul a c)

def lam (D C : Group A) (a b : A) := D.mul (D.inv a) (C.mul a b)

abbrev Rule (X : Type) := X × X → X × X

def inducedR (D C : Group A) : Rule A := fun (x,y) =>
  let z := lam D C x y
  let t := C.mul x y
  let w := D.mul (D.mul (D.inv t) x) t
  (z,C.mul (C.inv z) (D.mul z w))

def venkov (D : Group A) : Rule A := fun (a,b) =>
  (b,D.mul (D.mul (D.inv b) a) b)

def guitar (D C : Group A) (n : ℕ) (a : Fin n → A) : Fin n → A := fun i =>
  if i.val = 0 then a i
  else lam D C (((List.ofFn a).take i.val).foldl C.mul C.one) (a i)

def braidAt (r : Rule A) {n : ℕ} (i : ℕ) (h : i + 1 < n)
    (a : Fin n → A) : Fin n → A := fun j =>
  let t := r (a ⟨i,by omega⟩,a ⟨i + 1,h⟩)
  if j.val = i then t.1 else if j.val = i + 1 then t.2 else a j

def claim_1 : Prop :=
  ∀ (A : Type) (D C : Group A), skew D C →
    (∀ n, Function.Bijective (guitar D C n)) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (i : ℕ) (h : i + 1 < n),
      guitar D C n ∘ braidAt (inducedR D C) i h =
        braidAt (venkov D) i h ∘ guitar D C n

end Audit.A4877s9
