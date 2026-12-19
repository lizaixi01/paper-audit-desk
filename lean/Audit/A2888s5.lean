import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s5

inductive Action (α : Type*) where
  | null : Action α
  | active (v : ℝ) (told : Finset α) : Action α

def actIsActive {α : Type*} : Action α → Prop
  | Action.null => False
  | Action.active _ _ => True

def actValue {α : Type*} : Action α → ℝ
  | Action.null => 0
  | Action.active v _ => v

def actTold {α : Type*} : Action α → Finset α
  | Action.null => ∅
  | Action.active _ r => r

def NetworkNeighbors {α : Type*} (R : α → Finset α) : Prop :=
  ∀ i, (R i).Nonempty ∧ ∀ j, j ∈ R i → j ≠ i

def AllowedAction {α : Type*} [DecidableEq α]
    (R : α → Finset α) (i : α) (act : Action α) : Prop :=
  match act with
  | Action.null => True
  | Action.active v r => 0 ≤ v ∧ r ⊆ R i

def diffEdge {α : Type*} [DecidableEq α]
    (R : α → Finset α) (s : α) (a : α → Action α) (x y : α) : Prop :=
  if x = s then y ∈ R s
  else actIsActive (a x) ∧ y ∈ actTold (a x)

def receives {α : Type*} [DecidableEq α]
    (R : α → Finset α) (s : α) (a : α → Action α) (j : α) : Prop :=
  Relation.ReflTransGen (diffEdge R s a) s j

def diffEdgeAvoid {α : Type*} [DecidableEq α]
    (R : α → Finset α) (s : α) (a : α → Action α) (ban x y : α) : Prop :=
  x ≠ ban ∧ y ≠ ban ∧ diffEdge R s a x y

def receivesAvoid {α : Type*} [DecidableEq α]
    (R : α → Finset α) (s : α) (a : α → Action α) (ban j : α) : Prop :=
  Relation.ReflTransGen (diffEdgeAvoid R s a ban) s j

def DiffusionCritical {α : Type*} [DecidableEq α]
    (R : α → Finset α) (s : α) (a : α → Action α) (i j : α) : Prop :=
  i ≠ s ∧ j ≠ s ∧ i ≠ j ∧ actIsActive (a i) ∧ actIsActive (a j) ∧
    receives R s a j ∧ ¬ receivesAvoid R s a i j

noncomputable def criticalFollowers {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (i : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun j => DiffusionCritical R s a i j)

noncomputable def dSet {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (i : α) : Finset α := by
  classical
  exact if i ≠ s ∧ actIsActive (a i)
    then insert i (criticalFollowers R s a i)
    else ∅

noncomputable def criticalNodesOf {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (j : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => DiffusionCritical R s a x j)

noncomputable def cSet {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (j : α) : Finset α := by
  classical
  exact if j ≠ s ∧ actIsActive (a j)
    then insert j (criticalNodesOf R s a j)
    else ∅

def Feasible {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) : Prop :=
  a s = Action.null ∧
  (∀ i, i ≠ s → AllowedAction R i (a i)) ∧
  (∀ i, i ≠ s → ¬ receives R s a i → a i = Action.null)

noncomputable def feasibleTransform {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (i : α) : Action α := by
  classical
  exact if i = s then Action.null
    else if receives R s a i then a i
    else Action.null

def changeTold {α : Type*} [DecidableEq α]
    (a : α → Action α) (i : α) (r' : Finset α) : α → Action α :=
  Function.update a i
    (match a i with
     | Action.null => Action.null
     | Action.active v _ => Action.active v r')

noncomputable def maxReport {α : Type*} [DecidableEq α] [Fintype α]
    (a : α → Action α) (B : Finset α) : ℝ := by
  classical
  let S : Finset ℝ :=
    (B.filter (fun i => actIsActive (a i))).image (fun i => actValue (a i))
  exact if h : S.Nonempty then S.max' h else 0

noncomputable def minusD {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (i : α) : Finset α :=
  Finset.univ.erase s \ dSet R s a i

def IsTopBuyer {α : Type*} [DecidableEq α] [Fintype α]
    (s : α) (a : α → Action α) (m : α) : Prop :=
  m ≠ s ∧ actIsActive (a m) ∧
  ∀ j, j ≠ s → actIsActive (a j) → actValue (a j) ≤ actValue (a m)

def Before {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (x y : α) : Prop :=
  x ≠ y ∧ dSet R s a y ⊆ dSet R s a x ∧ dSet R s a y ≠ dSet R s a x

def ImmediateNext {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α)
    (C : Finset α) (x y : α) : Prop :=
  y ∈ C ∧ Before R s a x y ∧
  ∀ z, z ∈ C → z ≠ x → z ≠ y →
    ¬ (Before R s a x z ∧ Before R s a z y)

noncomputable def IsIDMCandidate {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (m x : α) : Prop :=
  x ∈ cSet R s a m ∧
  (x = m ∨
    ∃ y, ImmediateNext R s a (cSet R s a m) x y ∧
      actIsActive (a x) ∧
      actValue (a x) = maxReport a (minusD R s a y))

noncomputable def IsWinnerFromM {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (m w : α) : Prop :=
  IsTopBuyer s a m ∧
  IsIDMCandidate R s a m w ∧
  ∀ z, IsIDMCandidate R s a m z → ¬ Before R s a z w

noncomputable def IsIDMWinner {α : Type*} [DecidableEq α] [Fintype α]
    (R : α → Finset α) (s : α) (a : α → Action α) (w : α) : Prop :=
  ∃ m, IsWinnerFromM R s a m w

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (R : Fin n → Finset (Fin n)),
    NetworkNeighbors R →
    ∀ (a : Fin n → Action (Fin n)),
      Feasible R s a →
      ∀ i : Fin n,
        i ≠ s →
        actTold (a i) = R i →
        ∀ w,
          IsIDMWinner R s a w →
          i ∉ cSet R s a w →
          ∀ r' : Finset (Fin n),
            r' ⊆ R i →
            r' ≠ R i →
            ∀ w',
              IsIDMWinner R s
                (feasibleTransform R s (changeTold a i r')) w' →
              i ∉ cSet R s
                (feasibleTransform R s (changeTold a i r')) w'

end Audit.A2888s5
