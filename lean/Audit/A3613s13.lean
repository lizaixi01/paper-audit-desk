import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s13

def indepSetPred {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w

instance {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : Decidable (indepSetPred G s) :=
  Finset.decidableDforallFinset

def numOfIndepSets {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s => indepSetPred G s)).card

def completeBipartiteKdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun v w => Sum.isLeft v ∧ Sum.isRight w)

instance (d : ℕ) : DecidableRel (completeBipartiteKdd d).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def claim_1 : Prop :=
  ∀ (d N : ℕ), 1 ≤ d →
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = N → G.IsRegularOfDegree d →
        (numOfIndepSets G : ℝ)
            ≤ (numOfIndepSets (completeBipartiteKdd d) : ℝ) ^ ((N : ℝ) / (2 * d))
          ∧ (numOfIndepSets (completeBipartiteKdd d) : ℝ) ^ ((N : ℝ) / (2 * d))
            = ((2 : ℝ) ^ (d + 1) - 1) ^ ((N : ℝ) / (2 * d))

end Audit.A3613s13
