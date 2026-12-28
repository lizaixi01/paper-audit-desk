import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s24

def IsSubgradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin n), f x + inner ℝ d (z - x) ≤ f z

def IsProjection {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (p x : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, ‖x - p‖ ≤ ‖x - y‖

def InfinitelyOftenPositive {m : ℕ}
    (a : ℕ → Fin m → Fin m → ℝ) (j i : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a k i j

def StronglyConnectedInf {m : ℕ}
    (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j : Fin m,
    Relation.ReflTransGen
      (fun (u v : Fin m) => InfinitelyOftenPositive a u v) i j

def WeightsRule {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ η : ℝ,
    0 < η ∧ η < 1 ∧
    (∀ (k : ℕ) (i : Fin m), η ≤ a k i i) ∧
    (∀ (k : ℕ) (i j : Fin m), 0 < a k i j → η ≤ a k i j)

def DoublyStochastic {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ (k : ℕ) (i j : Fin m), 0 ≤ a k i j) ∧
  (∀ (k : ℕ) (i : Fin m), (∑ j : Fin m, a k i j) = 1) ∧
  (∀ (k : ℕ) (j : Fin m), (∑ i : Fin m, a k i j) = 1)

def BoundedIntercommunication {m : ℕ}
    (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ B : ℕ,
    1 ≤ B ∧
    ∀ (j i : Fin m), InfinitelyOftenPositive a j i →
      ∀ k : ℕ, ∃ r : ℕ, r < B ∧ 0 < a (k + r) i j

def SubgradientBoundedOn {m n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧
    ∀ (i : Fin m) (x d : EuclideanSpace ℝ (Fin n)),
      x ∈ X → IsSubgradient (f i) x d → ‖d‖ ≤ L

def FeasibleSet {m n : ℕ}
    (Xi : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, x ∈ Xi i}

def ObjectiveSum {m n : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, f i x

def OptimalSet {m n : ℕ}
    (Xi : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ FeasibleSet Xi ∧
    ∀ y : EuclideanSpace ℝ (Fin n), y ∈ FeasibleSet Xi →
      ObjectiveSum f x ≤ ObjectiveSum f y}

def WeightedEstimate {m n : ℕ}
    (a : ℕ → Fin m → Fin m → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, a k i j • x k j

def GeneratedByProjectedSubgradient {m n : ℕ}
    (Xi : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ)
    (alpha : ℕ → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, x 0 i ∈ Xi i) ∧
  (∀ k : ℕ, 0 < alpha k) ∧
  ∃ d : ℕ → Fin m → EuclideanSpace ℝ (Fin n),
    (∀ (k : ℕ) (i : Fin m),
      IsSubgradient (f i) (WeightedEstimate a x k i) (d k i)) ∧
    (∀ (k : ℕ) (i : Fin m),
      IsProjection (Xi i) (x (k + 1) i)
        (WeightedEstimate a x k i - (alpha k • d k i)))

def StepConditions (alpha : ℕ → ℝ) : Prop :=
  (∀ M : ℝ, ∃ N : ℕ, M ≤ (∑ k ∈ Finset.range N, alpha k)) ∧
  Summable (fun k : ℕ => (alpha k) ^ 2)

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (Xi : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ → Fin m → Fin m → ℝ)
    (alpha : ℕ → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    WeightsRule a →
    DoublyStochastic a →
    StronglyConnectedInf a →
    BoundedIntercommunication a →
    IsClosed X →
    Convex ℝ X →
    (∀ i : Fin m, Xi i = X) →
    (∀ i : Fin m,
      ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (f i)) →
    SubgradientBoundedOn X f →
    GeneratedByProjectedSubgradient Xi f a alpha x →
    StepConditions alpha →
    (OptimalSet Xi f).Nonempty →
    ∃ xstar : EuclideanSpace ℝ (Fin n),
      xstar ∈ OptimalSet Xi f ∧
      ∀ i : Fin m,
        Filter.Tendsto (fun k : ℕ => ‖x k i - xstar‖)
          Filter.atTop (nhds 0)

end Audit.A3619s24
