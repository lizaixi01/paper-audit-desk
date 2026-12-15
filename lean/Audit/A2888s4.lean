import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s4

open Classical

noncomputable def exReport {n : Nat} (a : Fin n → Option (Real × Finset (Fin n))) (i : Fin n) : Real :=
  match a i with
  | none => 0
  | some p => p.1

def exEdge {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ neb s) ∨ ∃ v r', a x = some (v, r') ∧ y ∈ r'

def exReceived {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (j : Fin n) : Prop :=
  Relation.ReflTransGen (exEdge neb s a) s j

def exReceivedWithout {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => x ≠ i ∧ y ≠ i ∧ exEdge neb s a x y) s j

def exCritical {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (i j : Fin n) : Prop :=
  i ≠ s ∧ j ≠ s ∧ i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧
    exReceived neb s a j ∧ ¬ exReceivedWithout neb s a i j

noncomputable def exD {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun j => exCritical neb s a i j))

noncomputable def exC {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun x => exCritical neb s a x i))

noncomputable def exNegD {n : Nat} (s : Fin n) (D : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (fun j => j ≠ s)) \ D

noncomputable def exVStar {n : Nat}
    (a : Fin n → Option (Real × Finset (Fin n))) (B : Finset (Fin n)) : Real :=
  (((B.filter (fun i => a i ≠ none)).image (fun i => exReport a i)).max).getD 0

noncomputable def exPickMaxNat {n : Nat} (B : Finset (Fin n)) (f : Fin n → Nat) (d : Fin n) : Fin n :=
  if h : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → f y ≤ f x then Classical.choose h else d

noncomputable def exPickMaxReal {n : Nat} (B : Finset (Fin n)) (f : Fin n → Real) (d : Fin n) : Fin n :=
  if h : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → f y ≤ f x then Classical.choose h else d

noncomputable def exParticipants {n : Nat} (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ≠ s ∧ a i ≠ none)

noncomputable def exM {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) : Finset (Fin n) → Fin n :=
  fun _ => exPickMaxReal (exParticipants s a) (fun i => exReport a i) s

noncomputable def exNext {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (owner i : Fin n) : Fin n :=
  exPickMaxNat
    (Finset.univ.filter (fun y => y ∈ exC neb s a owner ∧ y ≠ i ∧ exD neb s a y ⊂ exD neb s a i))
    (fun y => (exD neb s a y).card) i

noncomputable def exWinner {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) : Fin n :=
  let m := exPickMaxReal (exParticipants s a) (fun i => exReport a i) s
  exPickMaxNat
    (Finset.univ.filter (fun x =>
      x ∈ exC neb s a m ∧ a x ≠ none ∧
      (x = m ∨ exReport a x = exVStar a (exNegD s (exD neb s a (exNext neb s a m x))))))
    (fun x => (exD neb s a x).card) m

noncomputable def exPayIDM {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) (i : Fin n) : Real :=
  let w := exWinner neb s a
  if i = w then exVStar a (exNegD s (exD neb s a i))
  else if i ∈ exC neb s a w then
    exVStar a (exNegD s (exD neb s a i)) -
      exVStar a (exNegD s (exD neb s a (exNext neb s a w i)))
  else 0

def exFeasible {n : Nat} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (Real × Finset (Fin n))) : Prop :=
  (∀ i, i ≠ s → ¬ exReceived neb s a i → a i = none) ∧
  (∀ i, i ≠ s → ∀ v r', a i = some (v, r') → 0 ≤ v ∧ r' ⊆ neb i)

noncomputable def exUpdateVal {n : Nat}
    (a : Fin n → Option (Real × Finset (Fin n))) (i : Fin n) (newv : Real) :
    Fin n → Option (Real × Finset (Fin n)) :=
  fun j => if j = i then
    (match a j with
    | none => none
    | some p => some (newv, p.2))
  else a j

def claim_1 : Prop :=
  ∀ (n : Nat) (s : Fin n) (neb : Fin n → Finset (Fin n)),
    (∀ i, i ∉ neb i ∧ neb i ≠ ∅) →
    ∀ (a : Fin n → Option (Real × Finset (Fin n))), exFeasible neb s a →
    ∀ i, i ≠ s →
    ∀ newv : Real, 0 ≤ newv →
    exPayIDM neb s (exUpdateVal a i newv) i = exPayIDM neb s a i

end Audit.A2888s4
