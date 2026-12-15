import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s1

def isSubstring {α : Type*} (d s : List α) : Prop :=
  ∃ p q, s = p ++ d ++ q

def isProperPrefix {α : Type*} (p d : List α) : Prop :=
  List.IsPrefix p d ∧ p ≠ d

def isProperSuffix {α : Type*} (s d : List α) : Prop :=
  List.IsSuffix s d ∧ s ≠ d

def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] (alphabet : Set α) (hashSym dollarSym : α)
    (w : ℕ) (E : Set (List α)) (T : List α),
    1 ≤ w →
    (∀ a ∈ alphabet, hashSym < a) →
    (∀ a ∈ alphabet, dollarSym < a) →
    (∀ e ∈ E, e.length = w ∧ ∀ a ∈ e, a ∈ alphabet) →
    (∀ a ∈ T, a ∈ alphabet) →
    let E' : Set (List α) := E ∪ {[hashSym], List.replicate w dollarSym}
    let padded : List α := [hashSym] ++ T ++ List.replicate w dollarSym
    let D : Set (List α) :=
      {d | isSubstring d padded ∧
        (∃! p, isProperPrefix p d ∧ p ∈ E') ∧
        (∃! s, isProperSuffix s d ∧ s ∈ E') ∧
        (∀ u, isSubstring u d → u ∈ E' → isProperPrefix u d ∨ isProperSuffix u d)}
    let S : Set (List α) := {s | ∃ d ∈ D, List.IsSuffix s d ∧ w < s.length}
    ∀ s ∈ S, ∀ t ∈ S, List.IsPrefix s t → s = t

end Audit.A3499s1
