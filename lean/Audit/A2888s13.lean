import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s13

abbrev Buyer (n : ℕ) (s : Fin n) := {i : Fin n // i ≠ s}

def ValidAction {n : ℕ} (r : Fin n → Finset (Fin n)) (i : Fin n)
    (a : Option (NNReal × Finset (Fin n))) : Prop :=
  match a with
  | none => True
  | some q => q.2 ⊆ r i

def ProfileValid {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (a' : Buyer n s → Option (NNReal × Finset (Fin n))) : Prop :=
  ∀ i : Buyer n s, ValidAction r i.1 (a' i)

noncomputable def report {n : ℕ} {s : Fin n}
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (i : Buyer n s) : ℝ :=
  match a' i with
  | none => 0
  | some q => (q.1 : ℝ)

noncomputable def vstar {n : ℕ} {s : Fin n}
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (B : Set (Buyer n s)) : ℝ :=
  sSup {x : ℝ | ∃ i : Buyer n s, i ∈ B ∧ a' i ≠ none ∧ x = report a' i}

def Step {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n))) :
    Option (Buyer n s) → Option (Buyer n s) → Prop
  | none, some j => j.1 ∈ r s
  | some i, some j =>
      ∃ q : NNReal × Finset (Fin n), a' i = some q ∧ j.1 ∈ q.2
  | _, _ => False

def Reach {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (j : Buyer n s) : Prop :=
  Relation.ReflTransGen (Step r s a') none (some j)

def ReachFollowingOthers {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (j : Buyer n s) : Prop :=
  Reach r s (Function.update a' j none) j

def Feasible {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n))) : Prop :=
  ProfileValid r a' ∧
    ∀ j : Buyer n s, ¬ ReachFollowingOthers r s a' j → a' j = none

def Critical {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (i j : Buyer n s) : Prop :=
  i ≠ j ∧ a' i ≠ none ∧ a' j ≠ none ∧ Reach r s a' j ∧
    ¬ Reach r s (Function.update a' i none) j

def dSet {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (i : Buyer n s) : Set (Buyer n s) :=
  {j | j = i ∨ Critical r s a' i j}

def negD {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (i : Buyer n s) : Set (Buyer n s) :=
  {j | j ∉ dSet r s a' i}

def NextIn {α : Type} (seq : List α) (x y : α) : Prop :=
  ∃ pre post : List α, seq = pre ++ (x :: y :: post)

def BeforeIn {α : Type} (seq : List α) (x y : α) : Prop :=
  ∃ pre mid post : List α, seq = pre ++ (x :: (mid ++ (y :: post)))

def IsCriticalSequence {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (target : Buyer n s) (seq : List (Buyer n s)) : Prop :=
  seq ≠ [] ∧
  seq.getLast? = some target ∧
  seq.Nodup ∧
  (∀ x : Buyer n s, x ∈ seq ↔ x = target ∨ Critical r s a' x target) ∧
  (∀ x : Buyer n s, x ∈ seq → a' x ≠ none) ∧
  seq.IsChain (fun x y =>
    dSet r s a' y ⊆ dSet r s a' x ∧
    dSet r s a' y ≠ dSet r s a' x)

noncomputable def HighestValuation {n : ℕ} {s : Fin n}
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (m : Buyer n s) : Prop :=
  a' m ≠ none ∧
    ∀ j : Buyer n s, a' j ≠ none → report a' j ≤ report a' m

noncomputable def IdmCandidate {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (m : Buyer n s) (Cm : List (Buyer n s)) (x : Buyer n s) : Prop :=
  x = m ∨
    (x ∈ Cm ∧ x ≠ m ∧
      ∃ y : Buyer n s, NextIn Cm x y ∧
        report a' x = vstar a' (negD r s a' y))

noncomputable def IdmWinner {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (m : Buyer n s) (Cm : List (Buyer n s)) (w : Buyer n s) : Prop :=
  w ∈ Cm ∧ IdmCandidate r s a' m Cm w ∧
    ∀ x : Buyer n s, x ∈ Cm → IdmCandidate r s a' m Cm x →
      ¬ BeforeIn Cm x w

def AllocationValue (b : Bool) : ℝ :=
  if b then 1 else 0

def IdmAllocation {n : ℕ} {s : Fin n} (w i : Buyer n s) : Bool :=
  decide (i = w)

noncomputable def IdmPaymentEq {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (w : Buyer n s) (Cw : List (Buyer n s))
    (i : Buyer n s) (p : ℝ) : Prop :=
  (i = w ∧ p = vstar a' (negD r s a' i)) ∨
  (i ≠ w ∧ ∃ y : Buyer n s, NextIn Cw i y ∧
    p = vstar a' (negD r s a' i) - vstar a' (negD r s a' y)) ∨
  (i ≠ w ∧ (∀ y : Buyer n s, ¬ NextIn Cw i y) ∧ p = 0)

def Utility {n : ℕ} {s : Fin n} (v : Fin n → NNReal)
    (w i : Buyer n s) (p : ℝ) : ℝ :=
  AllocationValue (IdmAllocation w i) * (v i.1 : ℝ) - p

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (v : Fin n → NNReal)
    (a' : Buyer n s → Option (NNReal × Finset (Fin n)))
    (m : Buyer n s) (Cm : List (Buyer n s))
    (w : Buyer n s) (Cw : List (Buyer n s))
    (i : Buyer n s) (p : ℝ),
    (∀ x : Fin n, x ∉ r x ∧ (r x).Nonempty) →
    v s = 0 →
    Feasible r s a' →
    HighestValuation a' m →
    IsCriticalSequence r s a' m Cm →
    IdmWinner r s a' m Cm w →
    IsCriticalSequence r s a' w Cw →
    i ∈ Cw →
    i ≠ w →
    (∃ q : Finset (Fin n), a' i = some (v i.1, q)) →
    IdmPaymentEq r s a' w Cw i p →
    0 ≤ Utility v w i p

end Audit.A2888s13
