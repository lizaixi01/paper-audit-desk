import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s14

open scoped BigOperators

noncomputable def neighborsOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => G.Adj u v)

noncomputable def degreeOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ :=
  (neighborsOf G v).card

noncomputable def remainingDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w v : V) : ℕ :=
  ((neighborsOf G v) \ (neighborsOf G w)).card

noncomputable def polyOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ s.powerset.filter (fun I =>
    ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y), lam ^ I.card

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) (Delta : ℕ) (lam : ℝ),
    (∀ v, degreeOf G v ≤ Delta) →
    degreeOf G w = Delta →
    G.Connected →
    (∀ v, G.dist w v ≠ 0) →
    (∀ v, G.dist w v = 1 → v ∈ neighborsOf G w) →
    (∀ v, G.dist w v = 2 →
      remainingDegree G w v + ((neighborsOf G v) ∩ (neighborsOf G w)).card =
        degreeOf G v) →
    lam * polyOn G (Finset.univ \ (insert w (neighborsOf G w))) lam =
      lam *
        (∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 2),
          ((remainingDegree G w v + 1 : ℕ) * lam + 1) ^
            (1 / (remainingDegree G w v + 1 : ℝ))) *
        (∏ v ∈ Finset.univ.filter (fun v => 3 ≤ G.dist w v),
          ((degreeOf G v + 1 : ℕ) * lam + 1) ^
            (1 / (degreeOf G v + 1 : ℝ)))

end Audit.A3780s14
