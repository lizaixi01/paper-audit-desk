import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s3

open Classical

noncomputable def spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm := ⟨fun {_ _} h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

noncomputable def numCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : ℕ :=
  (G.cliqueFinset s).card

def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree (r + 1) →
    (∃ s : Finset (Fin n), G.IsNClique r s) →
    G ≠ turanGraph n r →
    spectralRadius G ^ r <
      ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (numCliques (turanGraph n r) s : ℝ) *
        spectralRadius G ^ (r - s)

end Audit.A3835s3
