import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2379

def factorial (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc*(i+1)) 1

def choose (n k : Nat) : Nat :=
  if k>n then 0 else factorial n / (factorial k * factorial (n-k))

def shapes : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | l+1, largest =>
    ((List.range largest).map fun k =>
      (shapes l (k+1)).map ((k+1)::·)).flatten

def core (t : Nat) (p : List Nat) : Bool :=
  p.zipIdx.all fun (r,i) => (List.range r).all fun j =>
    ((r-j) + ((p.drop (i+1)).filter fun lower => lower>j).length) % t != 0

def check (t l : Nat) : Bool :=
  ((shapes l (l*(t-1))).filter (core t)).length == choose (l+t-2) l

def claim_1 : Prop :=
  ∀ t l : Nat, 1 ≤ t → 1 ≤ l →
    ((shapes l (l*(t-1))).filter (core t)).length = choose (l+t-2) l

end Audit.A2379
