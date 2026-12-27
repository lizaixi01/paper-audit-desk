import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s12

def Reach {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen H.Adj u v

def Component {n : ℕ} (H : SimpleGraph (Fin n)) (u : Fin n) : Set (Fin n) :=
  {v | Reach H u v}

def ConnectedGraph {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, Reach H u v

def NextIndex {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩
  else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩

def OrderedPair {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

def CycleEdges {n k : ℕ} (c : Fin k → Fin n) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin k)).image
    (fun i : Fin k => OrderedPair (c i) (c (NextIndex i)))

def CycleEdgeSetIn {n : ℕ} (H : SimpleGraph (Fin n)) (S : Set (Fin n))
    (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ k : ℕ, ∃ c : Fin k → Fin n,
    3 ≤ k ∧ Function.Injective c ∧
    (∀ i : Fin k, H.Adj (c i) (c (NextIndex i))) ∧
    (∀ i : Fin k, c i ∈ S) ∧
    CycleEdges c = E

def OddCycleEdgeSetIn {n : ℕ} (H : SimpleGraph (Fin n)) (S : Set (Fin n))
    (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ k : ℕ, ∃ c : Fin k → Fin n,
    3 ≤ k ∧ k % 2 = 1 ∧ Function.Injective c ∧
    (∀ i : Fin k, H.Adj (c i) (c (NextIndex i))) ∧
    (∀ i : Fin k, c i ∈ S) ∧
    CycleEdges c = E

def EvenCycleEdgeSetIn {n : ℕ} (H : SimpleGraph (Fin n)) (S : Set (Fin n))
    (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ k : ℕ, ∃ c : Fin k → Fin n,
    3 ≤ k ∧ k % 2 = 0 ∧ Function.Injective c ∧
    (∀ i : Fin k, H.Adj (c i) (c (NextIndex i))) ∧
    (∀ i : Fin k, c i ∈ S) ∧
    CycleEdges c = E

def IsTreeGraph {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ConnectedGraph H ∧
    ∀ E : Finset (Fin n × Fin n), ¬ CycleEdgeSetIn H Set.univ E

def HasNoEvenCycle {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ E : Finset (Fin n × Fin n), ¬ EvenCycleEdgeSetIn H Set.univ E

def IsTreeComponent {n : ℕ} (H : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∀ E : Finset (Fin n × Fin n), ¬ CycleEdgeSetIn H (Component H u) E

def IsOddUnicyclicComponent {n : ℕ} (H : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∃ E : Finset (Fin n × Fin n),
    OddCycleEdgeSetIn H (Component H u) E ∧
    ∀ E' : Finset (Fin n × Fin n),
      CycleEdgeSetIn H (Component H u) E' → E' = E

def HasAtLeastTwoOddCyclesInComponent {n : ℕ} (H : SimpleGraph (Fin n))
    (u : Fin n) : Prop :=
  ∃ E1 E2 : Finset (Fin n × Fin n),
    OddCycleEdgeSetIn H (Component H u) E1 ∧
    OddCycleEdgeSetIn H (Component H u) E2 ∧ E1 ≠ E2

def HasAtLeastTwoTreeComponents {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n,
    IsTreeComponent H u ∧ IsTreeComponent H v ∧ ¬ Reach H u v

def IsTUGraph {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ u : Fin n, IsTreeComponent H u ∨ IsOddUnicyclicComponent H u

def HasExactlyOneTreeComponent {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ u : Fin n,
    IsTreeComponent H u ∧
    ∀ v : Fin n, IsTreeComponent H v → Reach H u v

def HasEvenCycleWithOutsideVertex {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (k : ℕ) (c : Fin k → Fin n) (v : Fin n),
    3 ≤ k ∧ k % 2 = 0 ∧ Function.Injective c ∧
    (∀ i : Fin k, H.Adj (c i) (c (NextIndex i))) ∧
    (∀ i : Fin k, c i ≠ v)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ H : SimpleGraph (Fin n),
    Set.ncard H.edgeSet = n - 1 →
      IsTreeGraph H ∨
      HasEvenCycleWithOutsideVertex H ∨
      (HasNoEvenCycle H ∧
        (∃ u : Fin n, HasAtLeastTwoOddCyclesInComponent H u) ∧
        HasAtLeastTwoTreeComponents H) ∨
      (IsTUGraph H ∧ HasExactlyOneTreeComponent H)

end Audit.A3111s12
