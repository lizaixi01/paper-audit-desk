import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2422

abbrev Edge := Nat×Nat

def edge (u v : Nat) : Edge := (min u v,max u v)

def cell (x y : Nat) : List Edge :=
  let a := 4*x+y
  let b := a+4
  [edge a b,edge b (b+1),edge (b+1) (a+1),edge (a+1) a]

def board (n : Nat) : List Edge :=
  (((List.range (2*n)).flatMap fun i => cell i 1) ++
   ((List.range n).flatMap fun i => cell (2*i+1) 0 ++ cell (2*i+1) 2)).eraseDups

def verticalFill (edges : List Edge) (col remaining : Nat) : Bool :=
  let a := 4*col
  if remaining=0 then true
  else if remaining=3 then edges.contains (a,a+1)
  else if remaining=6 then edges.contains (a+1,a+2)
  else if remaining=12 then edges.contains (a+2,a+3)
  else if remaining=15 then edges.contains (a,a+1) && edges.contains (a+2,a+3)
  else false

def allowedTransition (es : List Edge) (j incoming outgoing : Nat) : Bool :=
  let y := List.range 4
  let column := (y.filter (fun row => es.any (fun (a,b) =>
    a==4*j+row || b==4*j+row))).foldl (fun m row => m+2^row) 0
  let used := Nat.lor incoming outgoing
  Nat.land incoming outgoing==0 && Nat.land used column==used &&
    y.all (fun row => !outgoing.testBit row || es.contains (4*j+row,4*(j+1)+row)) &&
    verticalFill es j (Nat.xor used column)

def transferCount (n : Nat) : Nat :=
  let es := board n
  let masks := List.range 16
  let states := (List.range (2*n+1)).foldl (fun row j =>
    masks.map fun outgoing => (masks.map fun incoming =>
      if allowedTransition es j incoming outgoing then row[incoming]?.getD 0 else 0).sum)
    (1 :: List.replicate 15 0)
  states[0]?.getD 0

def claim_1 : Prop :=
  transferCount 0 = 1 ∧ transferCount 1 = 6 ∧
  ∀ n : Nat, 2 ≤ n → (transferCount n : Int) =
    6 * (transferCount (n-1) : Int) - 4 * (transferCount (n-2) : Int)

end Audit.A2422
