import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2373

def choices : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n==0 then [[]] else []
  | m+1, n =>
    ((List.range (n/(m+1)+1)).map fun k =>
      let tails := choices m (n-k*(m+1))
      if k==0 then tails else
        (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (k-1) (m+1,false) ++ t))).flatten

def overpartitionCount (n k marked parts : Nat) : Nat :=
  ((choices n n).filter fun p =>
    (p.all fun (v,bar) => !bar || v%k==0) &&
      (p.filter Prod.snd).length == marked && p.length == parts).length

def kPartitionCount (n k marked parts : Nat) : Nat :=
  ((choices n n).filter fun p =>
    (p.all fun (v,bar) => !bar || (p.filter fun x => x.1==v).length>=k) &&
      (p.filter Prod.snd).length == marked && p.length == parts).length

def claim_1 : Prop :=
  ∀ k marked m n : Nat, 1 ≤ k →
    overpartitionCount n k marked m =
      kPartitionCount n k marked (m + (k-1)*marked)

end Audit.A2373
