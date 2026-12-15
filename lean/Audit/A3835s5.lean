import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s5

open scoped Matrix

noncomputable def graphSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  sSup {x : ℝ | ∃ v : V → ℝ,
    v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = x • v}

def turanGraph (n r : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i ≠ j ∧ i.val % r ≠ j.val % r

def hasCliqueOfSize {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ t : Finset V, t.card = s ∧ G.IsClique (t : Set V)

def claim_1 : Prop :=
  ∀ r : ℕ, 0 < r →
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ¬ hasCliqueOfSize G (r + 1) →
        G ≠ turanGraph n r →
          graphSpectralRadius G < graphSpectralRadius (turanGraph n r)

end Audit.A3835s5
