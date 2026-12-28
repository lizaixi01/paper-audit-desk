import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s2

open scoped BigOperators

abbrev Buyer (n : ℕ) (s : Fin n) := {i : Fin n // i ≠ s}

abbrev Action (n : ℕ) := Option ({x : ℝ // 0 ≤ x} × Finset (Fin n))

abbrev Profile (n : ℕ) (s : Fin n) := Buyer n s → Action n

def ValidAction (n : ℕ) (r : Fin n → Finset (Fin n)) (i : Fin n) (x : Action n) : Prop :=
  match x with
  | none => True
  | some p => p.2 ⊆ r i

def actionSpread {n : ℕ} (x : Action n) : Finset (Fin n) :=
  match x with
  | none => ∅
  | some p => p.2

def reportedVal {n : ℕ} (x : Action n) : ℝ :=
  match x with
  | none => 0
  | some p => p.1.1

def ProfileValid (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) : Prop :=
  ∀ i : Buyer n s, ValidAction n r i.1 (a i)

def diffEdge (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (x y : Fin n) : Prop :=
  if h : x = s then y ∈ r s else y ∈ actionSpread (a ⟨x, h⟩)

def diffEdgeExcept (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i x y : Fin n) : Prop :=
  if h : x = s then y ∈ r s
  else if hxi : x = i then False
  else y ∈ actionSpread (a ⟨x, h⟩)

def ReceivesFromOthers (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Fin n) : Prop :=
  Relation.ReflTransGen (diffEdgeExcept n s r a i) s i

def Feasible (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) : Prop :=
  ProfileValid n s r a ∧
    ∀ i : Buyer n s, (¬ ReceivesFromOthers n s r a i.1) → a i = none

noncomputable def normalize (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) : Profile n s :=
  fun i =>
    letI : Decidable (ReceivesFromOthers n s r a i.1) := Classical.propDecidable _
    if ReceivesFromOthers n s r a i.1 then a i else none

def diffEdgeAvoid (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (k x y : Fin n) : Prop :=
  x ≠ k ∧ y ≠ k ∧ diffEdge n s r a x y

def ReceivesAvoid (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (k i : Fin n) : Prop :=
  Relation.ReflTransGen (diffEdgeAvoid n s r a k) s i

def CriticalNode (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i j : Buyer n s) : Prop :=
  i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧ ¬ ReceivesAvoid n s r a i.1 j.1

def InD (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i j : Buyer n s) : Prop :=
  j = i ∨ CriticalNode n s r a i j

noncomputable def removeD (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) : Profile n s :=
  fun j =>
    letI : Decidable (InD n s r a i j) := Classical.propDecidable _
    if InD n s r a i j then none else a j

def replaceAt (n : ℕ) (s : Fin n) (a : Profile n s) (i : Buyer n s) (x : Action n) : Profile n s :=
  Function.update a i x

def truthfulAction (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (v : Fin n → ℝ) (hv : ∀ i : Fin n, 0 ≤ v i) (i : Buyer n s) : Action n :=
  some (⟨v i.1, hv i.1⟩, r i.1)

abbrev Allocation (n : ℕ) (s : Fin n) := Profile n s → Buyer n s → Bool

abbrev Payment (n : ℕ) (s : Fin n) := Profile n s → Buyer n s → ℝ

def allocationVal (b : Bool) : ℝ := if b then 1 else 0

def AllocationFeasible (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (π : Allocation n s) : Prop :=
  ∀ (a : Profile n s), Feasible n s r a →
    (∑ i : Buyer n s, allocationVal (π a i) ≤ (1 : ℝ)) ∧
    (∀ i : Buyer n s, π a i = true → a i ≠ none)

def Welfare (n : ℕ) (s : Fin n) (π : Allocation n s) (a : Profile n s) : ℝ :=
  ∑ i : Buyer n s, allocationVal (π a i) * reportedVal (a i)

def EfficientAllocation (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (π : Allocation n s) : Prop :=
  AllocationFeasible n s r π ∧
    ∀ (a : Profile n s), Feasible n s r a →
      ∀ (π' : Allocation n s), AllocationFeasible n s r π' →
        Welfare n s π' a ≤ Welfare n s π a

noncomputable def vcgPayment (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (π : Allocation n s) (a : Profile n s) (i : Buyer n s) : ℝ :=
  Welfare n s π (removeD n s r a i) -
    (Welfare n s π a - allocationVal (π a i) * reportedVal (a i))

def IsVCGMechanism (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (π : Allocation n s) (p : Payment n s) : Prop :=
  EfficientAllocation n s r π ∧
    ∀ (a : Profile n s), Feasible n s r a →
      ∀ i : Buyer n s, p a i = vcgPayment n s r π a i

def utility (n : ℕ) (s : Fin n) (v : Fin n → ℝ) (π : Allocation n s) (p : Payment n s)
    (i : Buyer n s) (a : Profile n s) : ℝ :=
  allocationVal (π a i) * v i.1 - p a i

def IndividuallyRational (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (v : Fin n → ℝ) (hv : ∀ i : Fin n, 0 ≤ v i)
    (π : Allocation n s) (p : Payment n s) : Prop :=
  ∀ (i : Buyer n s) (ri' : Finset (Fin n)), ri' ⊆ r i.1 →
    ∀ (a : Profile n s), Feasible n s r a →
      a i = some (⟨v i.1, hv i.1⟩, ri') →
        0 ≤ utility n s v π p i a

def IncentiveCompatible (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n))
    (v : Fin n → ℝ) (hv : ∀ i : Fin n, 0 ≤ v i)
    (π : Allocation n s) (p : Payment n s) : Prop :=
  ∀ (i : Buyer n s) (x : Action n), ValidAction n r i.1 x →
    ∀ (a : Profile n s), Feasible n s r a →
      a i = truthfulAction n s r v hv i →
        utility n s v π p i a ≥
          utility n s v π p i (normalize n s r (replaceAt n s a i x))

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n)) (v : Fin n → ℝ)
    (hr : ∀ i : Fin n, i ∉ r i)
    (hne : ∀ i : Fin n, r i ≠ ∅)
    (hv : ∀ i : Fin n, 0 ≤ v i)
    (hvs : v s = 0)
    (π : Allocation n s) (p : Payment n s),
    IsVCGMechanism n s r π p →
      IndividuallyRational n s r v hv π p ∧
      IncentiveCompatible n s r v hv π p

end Audit.A2888s2
