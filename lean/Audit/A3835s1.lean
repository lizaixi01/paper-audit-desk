import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s1

def IsSClique {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def cliqueNumberIs {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  (∃ S : Finset (Fin n), S.card = r ∧ IsSClique G S) ∧
    ∀ t : ℕ, r < t → ∀ S : Finset (Fin n), S.card = t → ¬ IsSClique G S

noncomputable def cliqueCount {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powersetCard s |>.filter (fun S => IsSClique G S)).card

def turanGraph (r n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.1 % r ≠ j.1 % r

def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)),
    cliqueNumberIs G r →
      G = turanGraph r n ∨
        ∀ s : ℕ, 2 ≤ s → s ≤ r →
          cliqueCount G s < cliqueCount (turanGraph r n) s

end Audit.A3835s1
