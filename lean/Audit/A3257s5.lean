import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s5

inductive SymExpr where
  | one : SymExpr
  | elementary : Nat → SymExpr
  | cop : ℚ → Int → SymExpr → SymExpr
  | sum : List SymExpr → SymExpr

def Cop (q : ℚ) (m : Int) (P : SymExpr) : SymExpr :=
  .cop q m P

def C_alpha (q : ℚ) : List Nat → SymExpr
  | [] => .one
  | a :: rest => Cop q (Int.ofNat a) (C_alpha q rest)

def e_n (n : Nat) : SymExpr :=
  .elementary n

def Composition (n : Nat) (alpha : List Nat) : Prop :=
  alpha.all (fun x => 0 < x) ∧ alpha.sum = n

def compsFuel : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | fuel + 1, n =>
      (List.range (n + 1)).flatMap fun k =>
        if k = 0 then [] else (compsFuel fuel (n - k)).map (fun rest => k :: rest)

def compositions (n : Nat) : List (List Nat) :=
  compsFuel n n

def sumC_alpha (q : ℚ) (n : Nat) : SymExpr :=
  .sum ((compositions n).map (C_alpha q))

def claim_1 : Prop :=
  ∀ (q : ℚ) (n : Nat),
    e_n n = sumC_alpha q n

end Audit.A3257s5
