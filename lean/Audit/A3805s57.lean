import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s57

noncomputable def graphDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {u : V // G.Adj v u}

def walkExact {V : Type} (G : SimpleGraph V) (w : V) (k : ℕ) (v : V) : Prop :=
  Nat.rec (motive := fun _ : ℕ => V → Prop)
    (fun x : V => x = w)
    (fun (_ : ℕ) (ih : V → Prop) (x : V) => ∃ u : V, ih u ∧ G.Adj u x)
    k v

def atDistance {V : Type} (G : SimpleGraph V) (w v : V) (k : ℕ) : Prop :=
  walkExact G w k v ∧ ∀ j : ℕ, j < k → ¬ walkExact G w j v

def reachesFrom {V : Type} (G : SimpleGraph V) (w : V) : Prop :=
  ∀ v : V, ∃ k : ℕ, walkExact G w k v

noncomputable def distanceSphere {V : Type} [Fintype V]
    (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  letI : DecidablePred (fun v : V => atDistance G w v k) :=
    fun v : V => Classical.dec (atDistance G w v k)
  Finset.univ.filter (fun v : V => atDistance G w v k)

noncomputable def neighborsInFirstSphere {V : Type} [Fintype V]
    (G : SimpleGraph V) (w v : V) : ℕ :=
  Nat.card {u : V // G.Adj v u ∧ atDistance G w u 1}

noncomputable def remainingDegree {V : Type} [Fintype V]
    (G : SimpleGraph V) (w v : V) : ℕ :=
  graphDegree G v - neighborsInFirstSphere G w v

noncomputable def degreeFactor {V : Type} [Fintype V]
    (G : SimpleGraph V) (v : V) (lam : ℝ) : ℝ :=
  Real.rpow (((graphDegree G v : ℝ) + 1) * lam + 1)
    (1 / ((graphDegree G v : ℝ) + 1))

def isIndependentSet {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u v : V, u ∈ I → v ∈ I → ¬ G.Adj u v

noncomputable def independentSetPolynomial {V : Type} [Fintype V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI : DecidableEq V := Classical.decEq V
  letI : DecidablePred (fun I : Finset V => isIndependentSet G I) :=
    fun I : Finset V => Classical.dec (isIndependentSet G I)
  ∑ I : Finset V,
    if isIndependentSet G I then lam ^ I.card else 0

noncomputable def lowerBoundProduct {V : Type} [Fintype V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∏ v : V, degreeFactor G v lam

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) (lam : ℝ),
    0 < lam →
    reachesFrom G w →
    (∀ v : V, graphDegree G v ≤ graphDegree G w) →
    independentSetPolynomial G lam = lowerBoundProduct G lam →
      (∀ v : V, atDistance G w v 2 → remainingDegree G w v = graphDegree G v) ∧
      (∀ v : V, ¬ atDistance G w v 2)

end Audit.A3805s57
