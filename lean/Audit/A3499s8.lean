import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s8

def lexLess {α : Type} [LinearOrder α] (u v : List α) : Bool :=
  match (u.zip v).find? (fun p => decide (p.1 ≠ p.2)) with
  | some p => decide (p.1 < p.2)
  | none => decide (u.length < v.length)

def suffixArrayOf {α : Type} [LinearOrder α] (T : List α) : List ℕ :=
  (List.range T.length).mergeSort (fun i j => lexLess (T.drop i) (T.drop j))

def precedingPos (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

def bwtOf {α : Type} [LinearOrder α] [Inhabited α] (T : List α) : List α :=
  (suffixArrayOf T).map (fun i => T.getD (precedingPos T.length i) default)

def bwtRank {α : Type} [LinearOrder α] (B : List α) (c : α) (i : ℕ) : ℕ :=
  ((B.take i).filter (fun a => a = c)).length

def cArray {α : Type} [LinearOrder α] (T : List α) (c : α) : ℕ :=
  (T.filter (fun a => a < c)).length

def saInterval {α : Type} [LinearOrder α] (T s : List α) : List ℕ :=
  let sa := suffixArrayOf T
  (List.range sa.length).filter (fun k => List.isPrefixOf s (T.drop (sa.getD k 0)))

def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] [Inhabited α] (T P : List α) (i : ℕ),
    1 ≤ i → i + 1 < P.length →
    let b := (saInterval T (P.drop i)).headD 0 + 1
    let e := (saInterval T (P.drop i)).getLastD 0 + 1
    (saInterval T (P.drop (i - 1))).headD 0 + 1
      = bwtRank (bwtOf T) (P.getD (i - 1) default) (b - 1)
        + cArray T (P.getD (i + 1) default) + 1
    ∧ (saInterval T (P.drop (i - 1))).getLastD 0 + 1
      = bwtRank (bwtOf T) (P.getD (i - 1) default) e
        + cArray T (P.getD (i + 1) default)

end Audit.A3499s8
