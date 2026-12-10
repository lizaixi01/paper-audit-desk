import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1808

def choices : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n==0 then [[]] else []
  | m+1, n =>
    ((List.range (n/(m+1)+1)).map fun k =>
      let tails := choices m (n-k*(m+1))
      if k==0 then tails else
        (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (k-1) (m+1,false) ++ t))).flatten


def ordinary (k r : Nat) (p : List Nat) : Bool :=
  let odds := p.filter (fun i => i%2 == 1)
  odds.length == odds.eraseDups.length &&
  (p.filter (· ≤ 2)).length < r &&
  (p.zip (p.drop (k-1))).all (fun (a,b) =>
    if a%2 == 0 then a > b+2 else a ≥ b+2) &&
  ((p.zip (p.drop (k-2))).zipIdx).all (fun ((a,b),i) =>
    if a < b+2 || a == b+2 && a%2 == 0 then
      let w := (((p.drop i).take (k-1)).map (·/2)).sum
      w%2 == (r-1+(odds.filter (· ≤ a)).length)%2
    else true)

def key (p : Nat×Bool) : Nat := 2*p.1 + if p.2 then 1 else 0

def barred (k r : Nat) (p : List (Nat×Bool)) : Bool :=
  p.all (fun (x,b) => x%2 == 0 || b) &&
  (p.filter (fun a => key a ≤ 4)).length < r &&
  (p.zip (p.drop (k-1))).all (fun (a,b) =>
    if a.2 then key a ≥ key b+4 else key a > key b+4)

def distinctEven : Nat → Nat → Nat
  | 0,n => if n == 0 then 1 else 0
  | j+1,n => distinctEven j n +
    (if n ≥ 2*(j+1) then distinctEven j (n-2*(j+1)) else 0)

def check (k r n : Nat) : Bool :=
  let b0 := fun m => ((choices m m).filter (fun row =>
    row.all (fun p => !p.2) && ordinary k r (row.map Prod.fst))).length
  ((choices n n).filter (barred k r)).length ==
    (((List.range (n+1)).map (fun m => b0 m*distinctEven (n/2) (n-m))).sum)

def claim_1 : Prop := ∀ row : Fin 3, ∀ n : Fin 17,
  let (k,r) := ([(3,2),(4,2),(4,3)] : List (Nat×Nat))[row.val]!
  check k r n.val = true

end Audit.A1808
