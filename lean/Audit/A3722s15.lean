import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s15

def bitAt (x k : Nat) : Nat := (x / 2 ^ k) % 2

def bitsAreFive (s b0 b1 b2 b3 b4 : Nat) : Prop :=
  bitAt s 0 = b0 ∧ bitAt s 1 = b1 ∧ bitAt s 2 = b2 ∧
    bitAt s 3 = b3 ∧ bitAt s 4 = b4

def firstBitEight (s : Nat) : Nat :=
  if bitAt s 0 = 1 then 0
  else if bitAt s 1 = 1 then 1
  else if bitAt s 2 = 1 then 2
  else if bitAt s 3 = 1 then 3
  else if bitAt s 4 = 1 then 4
  else if bitAt s 5 = 1 then 5
  else if bitAt s 6 = 1 then 6
  else 0

def lambdaEight (s : Nat) : Nat :=
  Finset.sum (Finset.range 7)
    (fun k => bitAt s (firstBitEight s + k + 1) * 2 ^ (4 * k))

def Jpow (i : Nat) : Nat × Nat :=
  (1 + 3 * Finset.sum (Finset.range i) (fun j => 2 ^ (4 * j + 2)),
    3 * 2 ^ (4 * i + 2))

def shiftInterval (I : Nat × Nat) (c : Nat) : Nat × Nat :=
  (I.1 + c, I.2 + c)

def JEight (s : Nat) : Nat × Nat :=
  shiftInterval (Jpow (firstBitEight s))
    (2 ^ (4 * firstBitEight s + 6) * lambdaEight s)

def claim_1 : Prop :=
  bitsAreFive 8 0 0 0 1 0 ∧
  bitsAreFive 10 0 1 0 1 0 ∧
  bitsAreFive 15 1 1 1 1 0 ∧
  firstBitEight 8 = 3 ∧
  lambdaEight 8 = 0 ∧
  JEight 8 = Jpow 3 ∧
  Jpow 3 = shiftInterval (Jpow 3) (2 ^ 18 * 0) ∧
  JEight 8 = shiftInterval (Jpow 3) (2 ^ 18 * 0) ∧
  firstBitEight 10 = 1 ∧
  lambdaEight 10 = 2 ^ 4 ∧
  JEight 10 = shiftInterval (Jpow 1) (2 ^ 14) ∧
  JEight 10 = shiftInterval (Jpow 1) (2 ^ 10 * 2 ^ 4) ∧
  firstBitEight 15 = 0 ∧
  lambdaEight 15 = 273 ∧
  JEight 15 = shiftInterval (Jpow 0) (2 ^ 6 + 2 ^ 10 + 2 ^ 14) ∧
  JEight 15 = shiftInterval (Jpow 0) (2 ^ 6 * 273)

end Audit.A3722s15
