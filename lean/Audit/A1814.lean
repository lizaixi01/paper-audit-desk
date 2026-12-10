import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1814

abbrev Element := Nat×Nat

def mult (p : Nat) (a b : Element) : Element :=
  ((a.1*b.1+p-((a.2*b.2)%p))%p,(a.1*b.2+a.2*b.1)%p)

def pow (p : Nat) (a : Element) : Nat → Element
  | 0 => (1,0)
  | n+1 => mult p a (pow p a n)

def check (p a b : Nat) : Bool :=
  let values := (List.range 4).map fun i =>
    let x := mult p ((p-b)%p,a) (pow p (0,1) i)
    let y := pow p x p
    ((x.1+y.1)%p,(x.2+y.2)%p)
  let rhs := [2*a%p,(p-2*a%p)%p,2*b%p,(p-2*b%p)%p]
  values.all (fun x => x.2 == 0) &&
    (List.range p).all fun i =>
      (values.filter (fun x => x.1 == i)).length == (rhs.filter (· == i)).length

def claim_1 : Prop := ∀ i : Fin 4, let p := ([3,7,11,19] : List Nat)[i.val]!;
  (List.range p).all (fun a => (List.range p).all (check p a)) = true

end Audit.A1814
