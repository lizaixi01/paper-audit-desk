import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s8

noncomputable def cliqueCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Set.ncard {S : Finset V |
    S.card = r ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v}

def claim_1 : Prop :=
  ∀ (s t n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ s →
    s < t →
    t < n →
    cliqueCount G t > 0 →
    ((((t + 1 : ℕ) : ℚ) * (cliqueCount G (t + 1) : ℚ)) /
          (((t : ℕ) : ℚ) * (cliqueCount G t : ℚ)) -
        (n : ℚ) / (t : ℚ)) ≥
      ((((s + 1 : ℕ) : ℚ) * (cliqueCount G (s + 1) : ℚ)) /
          (((s : ℕ) : ℚ) * (cliqueCount G s : ℚ)) -
        (n : ℚ) / (s : ℚ))

end Audit.A2765s8
