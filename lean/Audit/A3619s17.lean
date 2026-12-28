import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s17

open scoped BigOperators

def IsProjection (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ s ∧ ∀ (q : EuclideanSpace ℝ (Fin n)), q ∈ s → ‖z - p‖ ≤ ‖z - q‖

def NonemptyClosedConvex (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  s.Nonempty ∧ IsClosed s ∧ Convex ℝ s

def WeightsRule (m : ℕ) (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    (∀ (k : ℕ) (i : Fin m), η ≤ a k i i) ∧
    (∀ (k : ℕ) (i : Fin m) (j : Fin m), 0 < a k i j → η ≤ a k i j)

def DoublyStochastic (m : ℕ) (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ (k : ℕ) (i : Fin m) (j : Fin m), 0 ≤ a k i j) ∧
  (∀ (k : ℕ) (i : Fin m), (∑ j : Fin m, a k i j) = 1) ∧
  (∀ (k : ℕ) (j : Fin m), (∑ i : Fin m, a k i j) = 1)

def InfiniteEdge (m : ℕ) (a : ℕ → Fin m → Fin m → ℝ) (j : Fin m) (i : Fin m) : Prop :=
  ∀ (N : ℕ), ∃ (k : ℕ), N ≤ k ∧ 0 < a k i j

def Connected (m : ℕ) (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∀ (j : Fin m) (i : Fin m),
    Relation.ReflTransGen (fun (u : Fin m) (v : Fin m) => InfiniteEdge m a u v) j i

def BoundedIntercommunication (m : ℕ) (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧
    ∀ (j : Fin m) (i : Fin m), InfiniteEdge m a j i →
      ∀ (k : ℕ), ∃ (r : ℕ), k ≤ r ∧ r < k + B ∧ 0 < a r i j

noncomputable def AuxiliarySequence {m : ℕ} {n : ℕ}
    (w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    : EuclideanSpace ℝ (Fin n) :=
  ((m : ℝ)⁻¹) • (∑ i : Fin m, w k i)

def ProjectedConsensusIterates (m : ℕ) (n : ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ (k : ℕ) (i : Fin m), x k i ∈ X i) ∧
  (∀ (k : ℕ) (i : Fin m),
    w k i = ∑ j : Fin m, (a k i j) • (x k j)) ∧
  (∀ (k : ℕ) (i : Fin m),
    IsProjection n (X i) (w k i) (x (k + 1) i))

def claim_1 : Prop :=
  ∀ (m : ℕ), ∀ (n : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
  ∀ (a : ℕ → Fin m → Fin m → ℝ),
  ∀ (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
  ∀ (w : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ (i : Fin m), NonemptyClosedConvex n (X i)) →
    (∃ z : EuclideanSpace ℝ (Fin n), ∀ (i : Fin m), z ∈ X i) →
    WeightsRule m a →
    DoublyStochastic m a →
    Connected m a →
    BoundedIntercommunication m a →
    ProjectedConsensusIterates m n X a x w →
    ∀ (i : Fin m),
      Filter.Tendsto
        (fun (k : ℕ) => ‖x k i - AuxiliarySequence w k‖)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (fun (k : ℕ) => ‖w k i - AuxiliarySequence w k‖)
        Filter.atTop (nhds (0 : ℝ))

end Audit.A3619s17
