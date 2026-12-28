import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s6

abbrev Buyer (n : ℕ) (s : Fin n) := {i : Fin n // i ≠ s}

abbrev Action (n : ℕ) := Option (NNReal × Finset (Fin n))

abbrev Profile (n : ℕ) (s : Fin n) := Buyer n s → Action n

def actionReport {n : ℕ} : Action n → NNReal
  | none => 0
  | some p => p.1

def actionSpread {n : ℕ} : Action n → Finset (Fin n)
  | none => ∅
  | some p => p.2

def InfoStep {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ r s) ∨
  ∃ h : x ≠ s, y ∈ actionSpread (a ⟨x, h⟩)

def InfoStepAvoiding {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s)
    (i x y : Fin n) : Prop :=
  x ≠ i ∧ y ≠ i ∧ InfoStep r a x y

def InfoStepExcept {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s)
    (i : Buyer n s) (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ r s) ∨
  (x ≠ i.val ∧ ∃ h : x ≠ s, y ∈ actionSpread (a ⟨x, h⟩))

def ReceivesFollowingOthers {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (i : Buyer n s) : Prop :=
  Relation.ReflTransGen (InfoStepExcept r a i) s i.val

def ActionValid {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (i : Buyer n s) (act : Action n) : Prop :=
  match act with
  | none => True
  | some p => p.2 ⊆ r i.val

def IsFeasible {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) : Prop :=
  (∀ i : Buyer n s, ActionValid r i (a i)) ∧
  (∀ i : Buyer n s, a i ≠ none → ReceivesFollowingOthers r a i)

noncomputable def normalizeProfile {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) : Profile n s :=
  fun i =>
    letI := Classical.propDecidable
    if ReceivesFollowingOthers r a i then a i else none

noncomputable def propFilter {α : Type*} [Fintype α] (p : α → Prop) : Finset α :=
  letI := Classical.propDecidable
  Finset.filter p Finset.univ

def IsCritical {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s)
    (i j : Buyer n s) : Prop :=
  IsFeasible r a ∧ i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧
  Relation.ReflTransGen (InfoStep r a) s j.val ∧
  ¬ Relation.ReflTransGen (InfoStepAvoiding r a i.val) s j.val

noncomputable def criticalDependents {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (i : Buyer n s) : Finset (Buyer n s) :=
  propFilter (fun j : Buyer n s => IsCritical r a i j)

noncomputable def dSet {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (i : Buyer n s) : Finset (Buyer n s) :=
  insert i (criticalDependents r a i)

noncomputable def dominators {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (i : Buyer n s) : Finset (Buyer n s) :=
  propFilter (fun x : Buyer n s => IsCritical r a x i)

noncomputable def criticalSeqSet {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (i : Buyer n s) : Finset (Buyer n s) :=
  insert i (dominators r a i)

noncomputable def SeqBefore {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s)
    (x y : Buyer n s) : Prop :=
  dSet r a y ⊆ dSet r a x ∧ dSet r a y ≠ dSet r a x

noncomputable def SeqSucc {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s)
    (i x y : Buyer n s) : Prop :=
  x ∈ criticalSeqSet r a i ∧ y ∈ criticalSeqSet r a i ∧
  SeqBefore r a x y ∧
  ∀ z : Buyer n s, z ∈ criticalSeqSet r a i →
    SeqBefore r a x z → SeqBefore r a z y → False

def maxReport {n : ℕ} {s : Fin n}
    (a : Profile n s) (B : Finset (Buyer n s)) : NNReal :=
  Finset.sup B (fun i => actionReport (a i))

noncomputable def outsideD {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (a : Profile n s) (i : Buyer n s) : Finset (Buyer n s) :=
  Finset.univ \ dSet r a i

def IsTieBreak {n : ℕ} {s : Fin n}
    (top : Profile n s → Option (Buyer n s)) : Prop :=
  ∀ a : Profile n s,
    match top a with
    | none => ∀ i : Buyer n s, a i = none
    | some m => a m ≠ none ∧
        ∀ j : Buyer n s, actionReport (a j) ≤ actionReport (a m)

noncomputable def RawAlloc {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (top : Profile n s → Option (Buyer n s))
    (a : Profile n s) (i : Buyer n s) : Prop :=
  match top a with
  | none => False
  | some m =>
      i = m ∨
      (i ∈ criticalSeqSet r a m ∧ i ≠ m ∧
        ∃ j : Buyer n s,
          SeqSucc r a m i j ∧
          actionReport (a i) = maxReport a (outsideD r a j))

noncomputable def WinnerIDM {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (top : Profile n s → Option (Buyer n s))
    (a : Profile n s) (w : Buyer n s) : Prop :=
  match top a with
  | none => False
  | some m =>
      w ∈ criticalSeqSet r a m ∧ RawAlloc r top a w ∧
      ∀ y : Buyer n s,
        y ∈ criticalSeqSet r a m →
        RawAlloc r top a y →
        ¬ SeqBefore r a y w

noncomputable def winnerOf {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (top : Profile n s → Option (Buyer n s))
    (a : Profile n s) : Option (Buyer n s) :=
  letI := Classical.propDecidable
  if h : ∃ w : Buyer n s, WinnerIDM r top a w then
    some (Classical.choose h)
  else
    none

noncomputable def allocIDM {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (top : Profile n s → Option (Buyer n s))
    (a : Profile n s) (i : Buyer n s) : Bool :=
  letI := Classical.propDecidable
  decide (winnerOf r top a = some i)

noncomputable def paymentIDM {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (top : Profile n s → Option (Buyer n s))
    (a : Profile n s) (i : Buyer n s) : ℝ :=
  match winnerOf r top a with
  | none => 0
  | some w =>
      letI := Classical.propDecidable
      if i = w then
        (maxReport a (outsideD r a i) : ℝ)
      else if i ∈ criticalSeqSet r a w then
        if h : ∃ j : Buyer n s, SeqSucc r a w i j then
          (maxReport a (outsideD r a i) : ℝ) -
            (maxReport a (outsideD r a (Classical.choose h)) : ℝ)
        else
          0
      else
        0

noncomputable def utilityIDM {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (v : Fin n → NNReal)
    (top : Profile n s → Option (Buyer n s))
    (i : Buyer n s) (a : Profile n s) : ℝ :=
  (if allocIDM r top a i then (v i.val : ℝ) else 0) - paymentIDM r top a i

def truthAction {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (v : Fin n → NNReal) (i : Buyer n s) : Action n :=
  some (v i.val, r i.val)

noncomputable def IDM_IR {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (v : Fin n → NNReal)
    (top : Profile n s → Option (Buyer n s)) : Prop :=
  ∀ (i : Buyer n s) (S : Finset (Fin n)),
    S ⊆ r i.val →
    ∀ a : Profile n s,
      IsFeasible r a →
      a i = some (v i.val, S) →
      utilityIDM r v top i a ≥ 0

noncomputable def IDM_IC {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (v : Fin n → NNReal)
    (top : Profile n s → Option (Buyer n s)) : Prop :=
  ∀ (i : Buyer n s) (act : Action n),
    ActionValid r i act →
    ∀ a : Profile n s,
      IsFeasible r a →
      a i = truthAction r v i →
      utilityIDM r v top i a ≥
        utilityIDM r v top i
          (normalizeProfile r (Function.update a i act))

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n)
    (r : Fin n → Finset (Fin n))
    (v : Fin n → NNReal)
    (top : Profile n s → Option (Buyer n s)),
    (∀ i : Fin n, i ∉ r i ∧ (r i).Nonempty) →
    v s = 0 →
    IsTieBreak top →
    IDM_IR r v top ∧ IDM_IC r v top

end Audit.A2888s6
