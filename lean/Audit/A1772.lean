import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic

set_option autoImplicit false

namespace Audit.A1772

def fanoLine (line : Fin 7) : List (Fin 7) :=
  ([[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]] :
    List (List (Fin 7)))[line.val]!

def chosenPoint (E : Fin 128) (p : Fin 7) : Prop :=
  E.val.testBit p.val = true

def fanoSpanning (E : Fin 128) : Prop :=
  ∃ a b c : Fin 7, chosenPoint E a ∧ chosenPoint E b ∧ chosenPoint E c ∧
    a < b ∧ b < c ∧ Nat.xor (a.val+1) (b.val+1) ≠ c.val+1

def generatedLine (E : Fin 128) (l : Fin 7) : Prop :=
  ∃ a b : Fin 7, a < b ∧ chosenPoint E a ∧ chosenPoint E b ∧
    a ∈ fanoLine l ∧ b ∈ fanoLine l

def validFanoMatching (E : Fin 128) (pick : Fin 7 → Fin 7) : Prop :=
  (∀ a, chosenPoint E a → a ∈ fanoLine (pick a) ∧ generatedLine E (pick a)) ∧
    (∀ a b, chosenPoint E a → chosenPoint E b → pick a = pick b → a = b)

def claim_1 : Prop :=
  ∀ E : Fin 128, fanoSpanning E → ∃ pick : Fin 7 → Fin 7, validFanoMatching E pick

end Audit.A1772
