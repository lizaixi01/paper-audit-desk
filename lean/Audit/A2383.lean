import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2383

abbrev Edge := Nat × Nat

def incident (e f : Edge) : Bool :=
  e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2

def checkGraph (n : Nat) (es : List Edge) : Bool :=
  let even := ((List.range n).filter fun v =>
    ((es.filter fun (a,b) => a == v || b == v).length)%2 == 0).length
  if even != 1 && even != 2 then true else
    (List.range (2^es.length)).any fun m =>
      let positive := (es.zipIdx.filter (fun (_,i) => m/2^i%2 == 1)).map Prod.fst
      2*positive.length ≤ n-1+es.length &&
      es.all fun e => 2*(positive.filter (incident e)).length >
        (es.filter (incident e)).length

def check (n : Nat) : Bool :=
  let es := (List.range n).flatMap fun b => (List.range b).map (·,b)
  (List.range (2^es.length)).all fun m =>
    checkGraph n ((es.zipIdx.filter (fun (_,i) => m/2^i%2 == 1)).map Prod.fst)

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n → check n = true

end Audit.A2383
