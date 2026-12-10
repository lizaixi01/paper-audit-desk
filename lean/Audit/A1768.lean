import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Audit.A1768

open scoped BigOperators

abbrev Cube (n : Nat) := Fin n → ZMod 2

def cubeWeight {n : Nat} (x : Cube n) : Nat :=
  (Finset.univ.filter (fun i => x i = 1)).card

def cubeParity {n : Nat} (x : Cube n) : ZMod 2 := ∑ i, x i

def cubeShift {n : Nat} (x m : Cube n) : Cube n := fun i => x i + m i

def cubeDual {n : Nat} (f : Cube n → ZMod 2) (x : Cube n) : ZMod 2 :=
  f x + cubeParity x

def sensitivePoint {n : Nat} (f : Cube n → ZMod 2) (k : Nat) (x : Cube n) : Prop :=
  ∀ m, 1 ≤ cubeWeight m → cubeWeight m ≤ k → f x ≠ f (cubeShift x m)

def dualSensitivePoint {n : Nat} (g : Cube n → ZMod 2) (k : Nat) (x : Cube n) : Prop :=
  ∀ m, 1 ≤ cubeWeight m → cubeWeight m ≤ k →
    (g x ≠ g (cubeShift x m) ↔ (cubeWeight m : ZMod 2) = 0)

def bitSign (b : ZMod 2) : Int := if b = 0 then 1 else -1

def cubeWalsh {n : Nat} (f : Cube n → ZMod 2) (a : Cube n) : Int :=
  ∑ x, bitSign (f x + ∑ i, a i * x i)

def claim_1 : Prop :=
  ∀ (n k : Nat) (f : Cube n → ZMod 2),
    (∃ x, sensitivePoint f k x) ↔ (∃ x, dualSensitivePoint (cubeDual f) k x)

def claim_2 : Prop :=
  ∀ (n k p : Nat) (f : Cube n → ZMod 2), (∃ x, sensitivePoint f k x) →
    (∀ a, p < cubeWeight a → cubeWalsh f a = 0) →
    (∃ x, dualSensitivePoint (cubeDual f) k x) ∧
      (∀ a, (cubeWeight a : Int) ≤ (n : Int)-(p : Int)-1 →
        cubeWalsh (cubeDual f) a = 0)

end Audit.A1768
