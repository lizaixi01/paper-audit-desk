import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s8

inductive SymFun
  | zero : SymFun
  | one : SymFun
  | elementary : Nat → SymFun
  | homogeneous : Nat → SymFun
  | add : SymFun → SymFun → SymFun
  | multiply : SymFun → SymFun → SymFun
  | dualMultiply : SymFun → SymFun → SymFun
  | scale : Rat → SymFun → SymFun
  | cop : Rat → Int → SymFun → SymFun
  | ek : Rat → Nat → Nat → SymFun

def copList (q : Rat) : List Nat → SymFun
  | [] => SymFun.one
  | a :: rest => SymFun.cop q (Int.ofNat a) (copList q rest)

def Cfun {n k : Nat} (q : Rat) (f : Fin k → Fin (n + 1)) : SymFun :=
  copList q (List.ofFn (fun i : Fin k => (f i).val))

noncomputable def compList (n k : Nat) : List (Fin k → Fin (n + 1)) :=
  (Finset.univ.filter (fun alpha : Fin k → Fin (n + 1) =>
    (∀ i, 0 < (alpha i).val) ∧ (∑ i, (alpha i).val) = n)).toList

noncomputable def sumC (q : Rat) (n k : Nat) : SymFun :=
  (compList n k).foldr (fun f acc => SymFun.add (Cfun q f) acc) SymFun.zero

def Efun (q : Rat) (n k : Nat) : SymFun :=
  SymFun.ek q n k

def claim_1 : Prop :=
  ∀ (n k : Nat) (q : Rat),
    0 ≤ k ∧ k < n →
      Efun q n k = sumC q n k

end Audit.A3257s8
