import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1811

def factorial (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc*(i+1)) 1

def choose (n k : Nat) : Nat :=
  if k>n then 0 else factorial n / (factorial k * factorial (n-k))

def cast (x : Nat) : Int := Int.ofNat x

def legendre (a : Int) (p : Nat) : Int :=
  let res := (a % cast p).toNat
  if res==0 then 0
  else if (List.range p).any (fun x => x*x%p==res) then 1 else -1

def check (p : Nat) : Bool :=
  let units := (List.range p).filter fun u =>
    Nat.gcd u p==1 && Nat.gcd (Int.natAbs (1-cast u)) p==1
  (List.range p).all fun c =>
    let actual := ((units.map fun x =>
      (units.filter fun y => (x*x+y*y)%p==c).length).sum)
    if p%2==0 then actual==0 else
      let pp := cast p
      let z := cast c
      let eps := legendre (-1) p
      let reduced := (2-pp)^2-(4-pp*cast (choose 2 c)) -
        eps*pp*(1-pp*(if c==0 then 1 else 0)) -
        2*eps*pp*(legendre (-z) p+legendre (1-z) p)
      cast actual*pp==reduced

def claim_1 : Prop := ∀ i : Fin 6, check (([3,4,5,6,7,10] : List Nat)[i.val]!) = true

end Audit.A1811
