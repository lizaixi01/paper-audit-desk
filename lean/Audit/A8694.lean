import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8694

open scoped Classical

noncomputable def middleVerts (n : ℕ) : Finset (Finset (Fin (2 * n + 1))) :=
  Finset.univ.filter (fun S : Finset (Fin (2 * n + 1)) => S.card = n ∨ S.card = n + 1)

def middleAdj {n : ℕ} (S T : Finset (Fin (2 * n + 1))) : Prop :=
  (S \ T).card + (T \ S).card = 1

def AdjacentList {α : Type} (Adj : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => Adj a b ∧ AdjacentList Adj (b :: l)

def firstOf {α : Type} : List α → Option α
  | [] => none
  | a :: _ => some a

def lastOf {α : Type} : List α → Option α
  | [] => none
  | [a] => some a
  | _ :: b :: l => lastOf (b :: l)

def HasHamiltonCycle {α : Type} [DecidableEq α] (V : Finset α) (Adj : α → α → Prop) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.toFinset = V ∧ AdjacentList Adj l ∧
    match firstOf l, lastOf l with
    | some a, some b => Adj b a
    | _, _ => True

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → HasHamiltonCycle (middleVerts n) (middleAdj (n := n))

end Audit.A8694
