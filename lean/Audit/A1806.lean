import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1806

def choices : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n==0 then [[]] else []
  | m+1, n =>
    ((List.range (n/(m+1)+1)).map fun k =>
      let tails := choices m (n-k*(m+1))
      if k==0 then tails else
        (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (k-1) (m+1,false) ++ t))).flatten

def check (n k : Nat) : Bool :=
  let all := choices n n
  let left := all.filter fun p => p.all fun (v,bar) => !bar || v%k==0
  let right := all.filter fun p =>
    p.all fun (v,bar) => !bar || (p.filter fun x => x.1==v).length>=k
  let marks := fun (p : List (Nat×Bool)) => (p.filter Prod.snd).length
  (List.range (n+1)).all fun a => (List.range (n+1)).all fun m =>
    (left.filter fun p => marks p==a && p.length==m).length ==
      (right.filter fun p => marks p==a && p.length==m+(k-1)*a).length

def claim_1 : Prop := ∀ n : Fin 13, ∀ k : Fin 4, check n.val (k.val+1) = true

end Audit.A1806
