import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s15

def cyclotomicAux (q m x : Nat) : Nat → Nat
  | 0 => x % m
  | (i + 1) => min ((x * q ^ i) % m) (cyclotomicAux q m x i)

def cyclotomicRepresentative (q n x : Nat) : Nat :=
  cyclotomicAux q (q ^ n - 1) x n

def galoisPower (q n : Nat) : Nat → ZMod (q ^ n - 1) → ZMod (q ^ n - 1)
  | 0 => fun x => x
  | (i + 1) => fun x => (q : ZMod (q ^ n - 1)) * galoisPower q n i x

def galoisOrbit (q n : Nat) (X Y : Finset (ZMod (q ^ n - 1))) : Prop :=
  ∃ j : Nat, j < n ∧ Y = X.image (galoisPower q n j)

def invF (q n : Nat) (X : Finset (ZMod (q ^ n - 1))) : Finset Nat :=
  X.image (fun x => cyclotomicRepresentative q n x.val)

def qSubspace (q n k : Nat) (X : Finset (ZMod (q ^ n - 1))) : Prop :=
  X.card = q ^ k - 1

def claim_1 : Prop :=
  ∀ (q n k : Nat), Nat.Prime q →
    1 ≤ n →
    1 ≤ k →
    k ≤ n →
    ∀ X Y : Finset (ZMod (q ^ n - 1)),
      qSubspace q n k X →
      qSubspace q n k Y →
      galoisOrbit q n X Y →
      invF q n X = invF q n Y

end Audit.A2706s15
