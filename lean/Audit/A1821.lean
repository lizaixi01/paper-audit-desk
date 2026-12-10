import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1821

abbrev Elem := Nat × Nat

def mul (p s b : Nat) (x y : Elem) : Elem :=
  ((x.1*y.1+b*x.2*y.2)%p,(x.1*y.2+x.2*y.1+s*x.2*y.2)%p)

def plus (p : Nat) (x y : Elem) : Elem := ((x.1+y.1)%p,(x.2+y.2)%p)

def powers (m : Elem → Elem → Elem) (x : Elem) : Nat → Elem
  | 0 => (1,0)
  | n+1 => m x (powers m x n)

def check (p s b : Nat) : Bool :=
  let field := (List.range p).flatMap fun a => (List.range p).map (a,·)
  let m := mul p s b
  let norms := field.map (fun x => (x,powers m x (p+1)))
  field.tail.all fun a =>
    let image := norms.map (fun (x,t) => m x (plus p a t))
    let v := powers m a (p-1)
    let v2 := plus p (m v v) (1,0)
    (image.eraseDups.length == field.length) == (p%3 != 1 && v2 == v)

def claim_1 : Prop :=
  (check 2 1 1 && check 3 0 2 && check 5 0 2 && check 7 0 3 && check 11 0 2) = true

end Audit.A1821
