import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2226

def allWords : List (List Nat) := (List.range 2).map (fun i => [0,i,0])
def collisions (w : List Nat) := (w.zip w.tail).countP (fun (a,b) => a==b)
def ascents (w : List Nat) := (w.zip w.tail).countP (fun (a,b) => a<b)
def wordsValue (z : Nat) := (allWords.map (fun w => (1+z)^collisions w*z^ascents w)).sum
def edgewiseValue (z : Nat) :=
  (((List.range 3).filter (fun p => p%2==0)).map (fun p => z^(p/2))).sum
def claim_1 : Prop := ∀ z : Nat, wordsValue z = edgewiseValue z
def claim_2 : Prop := wordsValue 1 = 5 ∧ edgewiseValue 1 = 2

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  exact (by decide +kernel : wordsValue 1 ≠ edgewiseValue 1) (h 1)

theorem prove_claim_2 : claim_2 := by unfold claim_2; decide +kernel

end Audit.A2226
