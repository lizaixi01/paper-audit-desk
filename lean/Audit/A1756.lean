import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1756

inductive Comparison where
  | equal | less | lessEqual

def accepts (operator : Comparison) (key query : Nat) : Bool :=
  match operator with
  | .equal => query == key
  | .less => decide (query < key)
  | .lessEqual => decide (query ≤ key)

def queryWeight (q : Nat) : Nat := ([90,1,8,1,0] : List Nat)[q]?.getD 0

def allQueryCosts (operators : List Comparison) : Nat → List Nat → List Nat
  | 0, classes => if classes.length ≤ 1 then [0] else []
  | fuel+1, classes =>
    if classes.length ≤ 1 then [0]
    else operators.flatMap (fun operator =>
      [1,3].flatMap (fun key =>
        let yes := classes.filter (accepts operator key)
        let no := classes.filter (fun q => !accepts operator key q)
        if yes.isEmpty || no.isEmpty then []
        else
          let cost := (classes.map queryWeight).sum
          (allQueryCosts operators fuel yes).flatMap (fun left =>
            (allQueryCosts operators fuel no).map (fun right => cost+left+right))))

def subproblemCosts (operators : List Comparison) : List Nat :=
  allQueryCosts operators 3 [1,2,3,4]

def equalityCosts (operators : List Comparison) (rootKey : Nat) : List Nat :=
  (allQueryCosts operators 2 ([1,2,3,4].erase rootKey)).map (fun cost =>
    ([1,2,3,4].map queryWeight).sum + cost)

def pictureProperty (operators : List Comparison) : Prop :=
  (subproblemCosts operators).min? = (equalityCosts operators 1).min? ∧
  (∃ c, (subproblemCosts operators).min? = some c) ∧
  (equalityCosts operators 3).min? ≠ (subproblemCosts operators).min?

def claim_1 : Prop :=
  pictureProperty [.less,.equal] ∧ pictureProperty [.less,.lessEqual,.equal]

end Audit.A1756
