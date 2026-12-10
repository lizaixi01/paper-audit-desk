import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1820

def inversions (p : List Nat) : Nat :=
  (p.zipIdx.map fun (a,i) => ((p.drop (i+1)).filter (· < a)).length).sum

def swaps (s : Nat) : List (Nat×Nat) :=
  (List.range s).flatMap fun j => (List.range j).map fun i => (i,j)

def weight (q : Nat) (target : List Nat) (pairs : List (Nat×Nat)) :
    Nat → List Nat → Nat
  | 0, p => if p == target then 1 else 0
  | f+1, p =>
    let inv := inversions p
    (pairs.map fun (i,j) =>
      let t := p.set i p[j]!
      let t := t.set j p[i]!
      (if inversions t < inv then q else 1)*weight q target pairs f t).sum

def recurrence (q : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | f+1, n+1 =>
    ((List.range (n+1)).map fun k =>
      (1+(n-k)*q)*Nat.choose n k*recurrence q f k*recurrence q f (n-k)).sum

def check (n q : Nat) : Bool :=
  let id := List.range (n+1)
  weight q (id.tail ++ [0]) (swaps (n+1)) n id == recurrence q n n

def claim_1 : Prop := ∀ n : Fin 4, ∀ q : Fin 5, check (n.val+1) q.val = true

end Audit.A1820
