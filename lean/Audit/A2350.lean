import Mathlib.Data.List.FinRange

set_option autoImplicit false

namespace Audit.A2350

abbrev Word := Fin 32

def hammingWeight (v : Nat) : Nat :=
  ((List.range 5).filter (fun i => v.testBit i)).length

def points : List Word :=
  (List.finRange 32).filter (fun v => hammingWeight v.val % 2 == 0)

def linked (u v : Word) : Bool :=
  hammingWeight (Nat.xor u.val v.val) == 4

def landmarks : List Word :=
  [0b00000,0b00011,0b01100,0b10001,0b00110,0b11000]

def equivalentAt (a : List Word) (u v : Word) : Bool :=
  a.all (fun z => linked u z == linked v z)

def block (a : List Word) (u : Word) : List Word :=
  points.filter (equivalentAt a u)

def uniformAcross (a : List Word) (u v : Word) : Bool :=
  (block a u).all (fun x => (block a v).all (fun y => linked x y == linked u v))

def allowedLandmark (z u v : Word) : Bool :=
  let a := landmarks.filter (fun a => a != z)
  !(equivalentAt a u v) && uniformAcross a u v

def claim_2 : Prop :=
  let z := landmarks.filter (fun a => a != 0b00110)
  block z 0b00011 = [0b00011] ∧ block z 0b01100 = [0b10100]

def predictedEquivalence (u v : Word) : Bool :=
  (u == v) || ([[0b00000,0b00101],[0b00011,0b10010],[0b00110,0b01010]] :
      List (List Word)).any (fun pair => pair.contains u && pair.contains v)

end Audit.A2350
