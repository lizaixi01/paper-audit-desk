import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s19

noncomputable def paper.P {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (fun p => p ∈ X ∧ ∀ y ∈ X, ‖x - p‖ ≤ ‖x - y‖)

noncomputable def paper.dist {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun y => ‖x - y‖) '' X)

def paper.interiorPoint {n m : ℕ} (Xs : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Prop :=
  0 < δ ∧ Metric.closedBall xbar δ ⊆ ⋂ i, Xs i

def paper.weightsRule {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧
  (∀ i k, η ≤ a k i i) ∧
  (∀ i j k, 0 < a k i j → η ≤ a k i j)

def paper.doublyStochastic {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ k i j, 0 ≤ a k i j) ∧
  (∀ k i, ∑ j, a k i j = 1) ∧
  (∀ k j, ∑ i, a k i j = 1)

def paper.edge {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (k : ℕ) (j i : Fin m) : Prop :=
  0 < a k i j

def paper.edgeInfty {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (j i : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k, N ≤ k ∧ paper.edge a k j i

def paper.connectivity {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, Relation.ReflTransGen (fun u v => paper.edgeInfty a u v) i j

def paper.boundedInterval {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (B : ℕ) : Prop :=
  1 ≤ B ∧
  ∀ j i : Fin m, paper.edgeInfty a j i →
    ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ t < k + B ∧ paper.edge a t j i

def paper.uniformWeights {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∀ k i j, a k i j = 1 / (m : ℝ)

def paper.consensusIterates {n m : ℕ} (Xs : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ) (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i k, x i (k + 1) = paper.P (Xs i) (∑ j, a k i j • x j k)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : 0 < m)
    (Xs : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hXs : ∀ i, (Xs i).Nonempty ∧ IsClosed (Xs i) ∧ Convex ℝ (Xs i))
    (xbar : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (hinterior : paper.interiorPoint Xs xbar δ)
    (a : ℕ → Fin m → Fin m → ℝ)
    (η : ℝ) (hweights : paper.weightsRule a η)
    (hdoubly : paper.doublyStochastic a)
    (hconn : paper.connectivity a)
    (B : ℕ) (hbound : paper.boundedInterval a B)
    (huniform : paper.uniformWeights a)
    (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n))
    (hx0 : ∀ i, x i 0 ∈ Xs i)
    (hx : paper.consensusIterates Xs a x),
    ∃ xtilde : EuclideanSpace ℝ (Fin n),
      xtilde ∈ ⋂ i, Xs i ∧
      (∀ i, Filter.Tendsto (x i) Filter.atTop (nhds xtilde)) ∧
      (∀ k : ℕ,
        ∑ i, ‖x i k - xtilde‖ ^ 2 ≤
          (1 - 1 / (4 * ((1 / δ) * ∑ i, ‖x i 0 - xbar‖) ^ 2)) ^ k *
            ∑ i, ‖x i 0 - xtilde‖ ^ 2)

end Audit.A3619s19
