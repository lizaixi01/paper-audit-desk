import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s8

open Finset

def preceder (S : List ℕ) (j : ℕ) : ℕ :=
  S.getD ((j + S.length - 1) % S.length) 0

def below (S w : List ℕ) : ℕ :=
  ((Finset.range S.length).filter (fun j => S.drop j < w)).card
def through (S w : List ℕ) : ℕ :=
  ((Finset.range S.length).filter (fun j =>
    S.drop j < w ∨ (S.drop j).take w.length = w)).card
def rankBelow (S w : List ℕ) (a : ℕ) : ℕ :=
  ((Finset.range S.length).filter (fun j =>
    S.drop j < w ∧ preceder S j = a)).card
def rankAbove (S w : List ℕ) (a : ℕ) : ℕ :=
  ((Finset.range S.length).filter (fun j =>
    (S.drop j < w ∨ (S.drop j).take w.length = w) ∧ preceder S j = a)).card
def countBefore (S : List ℕ) (a : ℕ) : ℕ := (S.filter (fun b => b < a)).length

-- Below and through are the suffix interval's left endpoint minus one and
-- its right endpoint. They also give an empty interval its insertion position.
def claim_1 : Prop :=
  ∀ (T P : List ℕ) (i a nxt : ℕ),
    (∀ c ∈ T, c ≠ 0) → (∀ c ∈ P, c ≠ 0) → 1 ≤ i →
    (P.drop (i-1)).head? = some a → (P.drop (i+1)).head? = some nxt →
    let S := T ++ [0]
    below S (a :: P.drop i) = rankBelow S (P.drop i) a + countBefore S nxt ∧
    through S (a :: P.drop i) = rankAbove S (P.drop i) a + countBefore S nxt

end Audit.A3499s8
