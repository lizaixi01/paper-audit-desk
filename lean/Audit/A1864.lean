import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1864

def pathWeight : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,h,left,_ => if h == 0 && left == 0 then 1 else 0
  | steps+1,m,h,left,used =>
    let up := pathWeight steps (m+1) (h+1) left used
    let down := if h == 0 then 0 else pathWeight steps (m+1) (h-1) left used
    let marked := if left == 0 then 0 else
      (m+1+used)*pathWeight steps (m+1) (h+1) (left-1) (used+1)
    up + down + marked

def dyckCount (n k : Nat) : Nat := pathWeight (2*n) 0 0 k 0

def binomialTerm (a : ℚ) : Nat → ℚ
  | 0 => 1
  | n+1 => binomialTerm a n * (4*(a + (n : ℚ))/((n : ℚ)+1))

def cTerm (k n : Nat) : ℚ :=
  if k == 0 then (if n == 0 then 1 else 0) - binomialTerm (-1/2) n
  else if k == 1 then binomialTerm (3/2) n - binomialTerm 1 n
  else (15/2)*binomialTerm (7/2) n - 8*binomialTerm 3 n + (1/2)*binomialTerm (5/2) n

def claim_1 : Prop :=
  (List.range 4).map (fun n => dyckCount n 0) = [1,1,2,5] ∧
  (List.range 4).map (fun n => dyckCount n 1) = [0,1,7,38] ∧
  (List.range 5).map (fun n => dyckCount n 2) = [0,0,7,106,1010] ∧
  (List.range 5).map (cTerm 0) = [0,2,2,4,10] ∧
  (List.range 5).map (cTerm 1) = [0,2,14,76,374] ∧
  (List.range 5).map (cTerm 2) = [0,14,212,2020,15480]

def claim_2 : Prop :=
  ∀ (z E : ℝ), E = z*(1+E^2) → E^2 ≤ 1 →
    Real.sqrt (1-4*z^2) = (1-E^2)/(1+E^2)

end Audit.A1864
