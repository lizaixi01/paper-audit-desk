import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2356

def insert (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | x::xs => (a::x::xs)::(insert a xs).map (x::·)

def perms : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (perms n).flatMap (insert n)

def formalCoeff : Nat → Nat → Nat
  | 0, m => if m == 1 then 1 else 0
  | n+1, 0 => 0
  | n+1, m+1 => (m+1)*formalCoeff n (m+1) + (n+1-m)*formalCoeff n m

def check (n : Nat) : Bool :=
  let values := (perms n).map fun p =>
    ((p.zip p.tail).filter (fun (a,b) => a < b)).length + 1
  (List.range (n+2)).all fun m => (values.filter (· == m)).length == formalCoeff n m

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n → check n = true

end Audit.A2356
