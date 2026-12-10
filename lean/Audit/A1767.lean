import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1767

inductive PellTile where
  | single (digit : Nat)
  | doubled

def pellWords (k : Nat) : Nat → List (List PellTile)
  | 0 => [[]]
  | 1 => (List.range k).map (fun r => [.single r])
  | n+2 =>
    (List.range k).flatMap (fun r => (pellWords k (n+1)).map (.single r :: ·)) ++
      (pellWords k n).map (.doubled :: ·)

def tileSign : List PellTile → Int
  | [] => 1
  | .single r :: tail => (-1 : Int)^r * tileSign tail
  | .doubled :: tail => -tileSign tail

def alphabetSign (k : Nat) : Int := ((List.range k).map (fun i => (-1 : Int)^i)).sum

def pellImbalance (k n : Nat) : Int := ((pellWords k n).map tileSign).sum

def oddPattern (n : Nat) : Int :=
  if n%3 = 2 then 0 else if n%6 < 3 then 1 else -1

def claim_1 : Prop :=
  ∀ k : Nat, 2 ≤ k → pellImbalance k 0 = 1 ∧ pellImbalance k 1 = alphabetSign k ∧
    ∀ n, pellImbalance k (n+2) = alphabetSign k * pellImbalance k (n+1) - pellImbalance k n

def claim_2 : Prop :=
  ∀ k : Nat, 2 ≤ k →
    (k%2 = 0 → ∀ n, pellImbalance k (2*n) = (-1 : Int)^n ∧ pellImbalance k (2*n+1) = 0) ∧
    (k%2 = 1 → ∀ n, pellImbalance k n = oddPattern n)

end Audit.A1767
