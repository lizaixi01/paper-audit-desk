import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1680

def schubertChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => schubertChoose n k + schubertChoose n (k + 1)

def schubertCoeff (n k : Int) : Int :=
  if k < 0 || n < k then 0 else Int.ofNat (schubertChoose n.toNat k.toNat)

def schubertF (a b t : Nat) (c : Int) : Int :=
  ((List.range (a + b + 1)).map fun j =>
    ((-1 : Int) ^ j) * schubertCoeff (Int.ofNat (a+b)) (Int.ofNat j) *
    schubertCoeff ((Int.ofNat t + 1) * (Int.ofNat b - Int.ofNat j) + Int.ofNat a + c - 1)
      (Int.ofNat (a+b) - 1)).sum

def schubertVectors (t : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range (t + 1)).flatMap fun i => (schubertVectors t n).map (i :: ·)

def schubertCount (t n s : Nat) : Nat :=
  ((schubertVectors t n).filter (fun v => v.sum == s)).length

def claim_1 : Prop :=
  ∀ a b t : Nat, schubertF (a + 1) b t 0 =
    ((List.range (t + 1)).map (fun i => schubertF a b t (-Int.ofNat i))).sum

def boundedSchubertCount (a b t : Nat) (c : Int) : Nat :=
  ((schubertVectors t (a + b)).filter
    (fun v => Int.ofNat v.sum == Int.ofNat (b * t) + c)).length

def claim_2 : Prop :=
  ∀ (a b t : Nat) (c : Int),
    schubertF a b t c = Int.ofNat (boundedSchubertCount a b t c)

end Audit.A1680
