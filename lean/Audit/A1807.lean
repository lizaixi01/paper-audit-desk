import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1807

def mpow (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f+1, b, e =>
    if e == 0 then 1 else
      let h := mpow m f (b*b%m) (e/2)
      if e%2 == 0 then h else b*h%m

def check (n d p a b : Nat) : Bool :=
  let m := if (n+1)%d == 0 then p^2 else p
  let phi := if m == p then p-1 else p*(p-1)
  let inv := fun x => mpow m 16 x (phi-1)
  let q := inv 2
  let qpow := mpow m 16 q
  let oneMinus := fun x => (m+1-(x%m))%m
  let qint := fun j => oneMinus (qpow j)*inv (oneMinus q)%m
  let factors := [a,inv a,b,inv b,1,1]
  let (_,total,units) := (List.range (n-1)).foldl (fun (w,s,ok) i =>
    let k := i+1
    let started := qpow (1+d*i)
    let ended := qpow (d*k)
    let den := factors.map fun x => oneMinus (x*ended)
    let ratio := factors.foldl (fun z x =>
      z*oneMinus (x*started)*inv (oneMinus (x*ended))%m) w
    let term := qint (2*d*k+1)*qpow ((2*d-3)*k)*ratio
    (ratio,(s+term)%m,ok && den.all (fun x => x%p != 0))) (1,1,true)
  units && total == 0

def claim_1 : Prop := ∀ row : Fin 6,
  let (n,d,p) := ([(3,4,7),(3,5,7),(5,3,31),(5,7,31),(7,4,127),(7,3,127)] :
    List (Nat×Nat×Nat))[row.val]!
  check n d p 3 5 = true ∧ check n d p 5 6 = true

end Audit.A1807
