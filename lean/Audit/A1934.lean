import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A1934

def residues (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap (fun a => (List.range p).map (fun b => (a,b)))

def act (p : Nat) (a b v : Nat × Nat) : Nat × Nat :=
  ((a.1*v.1+b.1*v.2)%p,(a.2*v.1+b.2*v.2)%p)

def onto (p : Nat) (a b : Nat × Nat) : Bool :=
  let v := residues p
  let image := v.map (act p a b)
  v.all (fun u => image.contains u)

def surjectionCount (p : Nat) : Nat :=
  ((residues p).flatMap (fun a => ((residues p).filter (onto p a)).map (fun b => (a,b)))).length

def nonsingular (p : Nat) (a b : Nat × Nat) : Bool :=
  (a.1*b.2)%p != (a.2*b.1)%p

def determinantCount (p : Nat) : Nat :=
  ((residues p).flatMap (fun a =>
    ((residues p).filter (nonsingular p a)).map (fun b => (a,b)))).length

def printedCount (p : Nat) : Nat := (p^2-1)*(p^2-p)

def claim_1 : Prop :=
  surjectionCount 2 = printedCount 2 ∧ surjectionCount 3 = printedCount 3

def claim_2 : Prop := determinantCount 5 = printedCount 5

end Audit.A1934
