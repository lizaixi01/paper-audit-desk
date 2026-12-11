import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A2367

def selectedPairs : List (Nat × Nat) := [(1,1),(2,1),(1,2),(3,2),(2,3)]

def coloredWeight (small k : Nat) : Nat → Nat → Int
  | 0, n => if n=0 then 1 else 0
  | j+1, n =>
    let v := j+1
    if v<small then coloredWeight small k j n
    else
      let bound := if v%2=1 then n/v else 1
      ((List.range (bound+1)).map fun blue =>
        ((List.range (bound+1)).map fun green =>
          if (blue+green)*v≤n ∧ (v%2=1 ∨ blue=0 ∨ small+2*k-1≤v) then
            (if v%2=1 then 1 else (-1 : Int)^blue) *
              coloredWeight small k j (n-(blue+green)*v)
          else 0).sum).sum

def collapsedProduct (small k : Nat) : Nat → Nat → Int
  | 0, n => if n=0 then 1 else 0
  | j+1, n =>
    let v := j+1
    if v<small then collapsedProduct small k j n
    else if v%2=1 then
      ((List.range (n/v+1)).map fun c =>
        (Int.ofNat c+1)*collapsedProduct small k j (n-c*v)).sum
    else
      let a := collapsedProduct small k j n
      if v<small+2*k-1 then
        a+(if v≤n then collapsedProduct small k j (n-v) else 0)
      else
        a-(if 2*v≤n then collapsedProduct small k j (n-2*v) else 0)

def throughSmallest (coeff : Nat → Nat → Nat → Nat → Int) (k m n : Nat) : Int :=
  ((((List.range (n/m)).map (·+1)).filter (fun s => s%2==1)).map
    (fun s => coeff s k n (n-m*s))).sum

def paperComparison (km : Nat × Nat) (n : Nat) : Prop :=
  throughSmallest coloredWeight km.1 km.2 n = throughSmallest collapsedProduct km.1 km.2 n ∧
    0 < throughSmallest coloredWeight km.1 km.2 n

def claim_1 : Prop :=
  ∀ k m n : Nat, 1 ≤ k → 1 ≤ m → m ≤ n →
    0 < throughSmallest coloredWeight k m n

end Audit.A2367
