import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A1983

def cycleComplementEdge (m i j : Nat) : Prop :=
  1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ m ∧ i ≠ j ∧
  i+1 ≠ j ∧ j+1 ≠ i ∧ ¬ (i=1 ∧ j=m) ∧ ¬ (j=1 ∧ i=m)

def claim_1 : Prop :=
  ∀ m a b c : Nat, 4 ≤ m → 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m →
    1 ≤ c → c ≤ m → a ≠ b → a ≠ c → b ≠ c →
    b%3 = c%3 → a%3 ≠ b%3 → cycleComplementEdge m a b ∨ cycleComplementEdge m a c

def reach (width rows tail i j : Nat) : Prop :=
  1 ≤ i ∧ i ≤ rows ∧ 1 ≤ j ∧ j ≤ width ∧ (i=rows → j ≤ tail)

def claim_2 : Prop := reach 4 4 2 4 3

def countExistingEdges : Nat :=
  let n := 16
  let t := 4
  let s := 2
  n-2+t+1+s*Nat.choose t 2+(4-s)*Nat.choose (t-1) 2

def countPrintedEdges : Nat :=
  let n := 16
  let t := 4
  let s := 2
  let ell := 7
  n+t+s*Nat.choose t 2+(ell+1+3*4-n)*Nat.choose 3 2

def claim_3 : Prop := countExistingEdges = countPrintedEdges

def rimSlotColor (i j : Nat) : Nat :=
  if i%3 = j%3 then
    if i%3 = 1 then 2 else if i%3 = 2 then 3 else 1
  else 4

def claim_4 : Prop :=
  cycleComplementEdge 5 2 5 ∧
    ([(1:Nat),2,rimSlotColor 2 5].Nodup)

end Audit.A1983
