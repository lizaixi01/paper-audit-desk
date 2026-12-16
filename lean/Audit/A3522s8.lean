import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s8

open Classical in
noncomputable def adjacencyMatrixOf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.of fun v w => if G.Adj v w then 1 else 0

open Classical in
noncomputable def lambdaOne {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {μ : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ (adjacencyMatrixOf G).mulVec v = μ • v}

def isRNet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ v : V, ∃ w ∈ S, ∃ p : G.Walk v w, p.length ≤ r

def claim_1 : Prop :=
  ∀ (r : ℕ), 0 < r →
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [∀ v w, Decidable (G.Adj v w)] (S : Finset V),
      isRNet G r (↑S : Set V) →
      (Sᶜ : Finset V).Nonempty →
      (lambdaOne (G.induce ((↑Sᶜ : Finset V) : Set V))) ^ (2 * r)
        ≤ (lambdaOne G) ^ (2 * r) - 1

end Audit.A3522s8
