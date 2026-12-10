import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1789

def blockHistories : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (blockHistories n).flatMap fun row =>
    (1::row) :: (List.range row.length).map (fun index => row.modify index (·+1))

def signedStirling : Nat → Nat → Int
  | 0, k => if k=0 then 1 else 0
  | _+1, 0 => 0
  | n+1, k+1 => signedStirling n k - (n : Int)*signedStirling n (k+1)

def matsunaga : Nat → Nat → Int
  | 0, _ => 0
  | 1, _ => 0
  | n+2, k => if k=0 ∨ n+2<k then 0 else
    let beta := ((blockHistories (n+2)).filter (fun row => row.all (fun x => decide (1<x)))).length
    (Int.ofNat (n+2))*matsunaga (n+1) k + (beta : Int)*signedStirling (n+2) k

def statedBellFormula (n : Nat) : Prop :=
  let factor : Int := Nat.factorial n
  let sum := ((List.range n).map
    (fun (j : Nat) => matsunaga n (j+1) * (n : Int)^(j+1))).sum
  factor * (Int.ofNat (blockHistories n).length) = factor + sum

def claim_1 : Prop := ∀ n : Fin 7, statedBellFormula (n.val+1)

end Audit.A1789
