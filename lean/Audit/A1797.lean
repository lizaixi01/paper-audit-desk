import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1797

def choices : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n==0 then [[]] else []
  | m+1, n =>
    ((List.range (n/(m+1)+1)).map fun k =>
      let tails := choices m (n-k*(m+1))
      if k==0 then tails else
        (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (k-1) (m+1,false) ++ t))).flatten

def valid (p : List (Nat×Bool)) : Bool :=
  p.all fun (v,bar) => if v%2==0 then !bar
    else (p.filter fun (u,b) => v==u && bar==b).length <=1

def first (n : Nat) : Nat :=
  ((choices n n).filter fun p => valid p &&
    (p.foldl (fun size (v,_) => max size v) 0)%2==0).length

def second (n : Nat) : Nat :=
  ((choices n n).filter fun p =>
    let even := (p.filter fun v => v.1%2==0).length
    valid p && p.all (fun (v,_) => if v%2==0 then v%4==2 else v<2*even)).length

def sigma (n : Nat) : Nat :=
  ((((List.range n).map (·+1)).filter fun d => n%d==0)).sum

def claim_1 : Prop := ∀ n : Fin 6, first (4*n.val+1) % 4 = 0

def claim_2 : Prop := ∀ n : Fin 11, second (2*n.val) % 4 = sigma (8*n.val+1) % 4

end Audit.A1797
