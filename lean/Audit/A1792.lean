import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1792

def distinctParts : Nat → Nat → List (List Nat)
  | 0, n => if n=0 then [[]] else []
  | j+1, n => distinctParts j n ++
    (if j+1≤n then (distinctParts j (n-(j+1))).map ((j+1)::·) else [])

def oddOverEven (xs : List Nat) : Bool :=
  xs.all (fun x => x%2==0 || xs.all (fun y => y%2==1 || decide (y<x)))

def partitionsWith (m n : Nat) (condition : List Nat → Bool) : Int :=
  Int.ofNat ((distinctParts n n).filter (fun xs => xs.length==m && condition xs)).length

def publishedDifference (m n : Nat) : Prop :=
  partitionsWith m n oddOverEven - partitionsWith m (n-1) oddOverEven =
    partitionsWith m n (fun xs => xs.all (fun x => x%2==1)) -
      partitionsWith m (n-1) (fun xs => xs.all (fun x => x%2==0))

def claim_1 : Prop := ∀ i : Fin 5, ∀ j : Fin 16, publishedDifference (i.val+1) (j.val+1)

end Audit.A1792
