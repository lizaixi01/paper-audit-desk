import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s15

def ccInfinitelyOften (p : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ p k

def ccReachable {m : ℕ} (edge : Fin m → Fin m → Prop) (u v : Fin m) : Prop :=
  Relation.ReflTransGen edge u v

def ccStronglyConnected {m : ℕ} (edge : Fin m → Fin m → Prop) : Prop :=
  ∀ u v : Fin m, ccReachable edge u v

def ccWeightsRule {m : ℕ} (η : ℝ) (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  0 < η ∧ η < 1 ∧
  (∀ (k : ℕ) (i : Fin m), η ≤ a k i i) ∧
  (∀ (k : ℕ) (i j : Fin m), 0 < a k i j → η ≤ a k i j)

def ccDoublyStochastic {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ (k : ℕ) (i j : Fin m), 0 ≤ a k i j) ∧
  (∀ (k : ℕ) (i : Fin m),
    (Finset.univ : Finset (Fin m)).sum (fun j => a k i j) = 1) ∧
  (∀ (k : ℕ) (j : Fin m),
    (Finset.univ : Finset (Fin m)).sum (fun i => a k i j) = 1)

def ccEdge {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (k : ℕ) (j i : Fin m) : Prop :=
  0 < a k i j

def ccEInfinity {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (j i : Fin m) : Prop :=
  ccInfinitelyOften (fun k : ℕ => ccEdge a k j i)

def ccConnected {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ccStronglyConnected (ccEInfinity a)

def ccBoundedIntervals {m : ℕ} (B : ℕ) (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  1 ≤ B ∧
  ∀ (j i : Fin m), ccEInfinity a j i →
    ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ r < k + B ∧ 0 < a r i j

def ccWeightMatrix {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun j i => a k i j

noncomputable def ccTransition {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (s k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Nat.rec (motive := fun _ : ℕ => Matrix (Fin m) (Fin m) ℝ)
    (ccWeightMatrix a s)
    (fun n acc => acc * ccWeightMatrix a (s + n + 1))
    (k - s)

def ccBzero (m B : ℕ) : ℕ :=
  (m - 1) * B

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (a : ℕ → Fin m → Fin m → ℝ) (η : ℝ) (B : ℕ),
      ccWeightsRule η a →
      ccDoublyStochastic a →
      ccConnected a →
      ccBoundedIntervals B a →
      ∀ (s k : ℕ), s ≤ k →
        ∀ (i j : Fin m),
          |(ccTransition a s k) j i - (1 : ℝ) / (m : ℝ)| ≤
            2 * ((1 + Real.rpow η (-(ccBzero m B : ℝ))) /
                  (1 - Real.rpow η (ccBzero m B : ℝ))) *
              Real.rpow (1 - Real.rpow η (ccBzero m B : ℝ))
                (((k - s : ℕ) : ℝ) / (ccBzero m B : ℝ))

end Audit.A3619s15
