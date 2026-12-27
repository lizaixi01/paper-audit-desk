import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s2

def containsBalancedCompletePartite {V : Type} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ f : (Fin a × Fin b) → V, Function.Injective f ∧
    ∀ x y : Fin a × Fin b, x.1 ≠ y.1 → G.Adj (f x) (f y)

noncomputable def edgeCount {V : Type} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

def claim_1 : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (r p : ℕ), 0 < r → 0 < p →
    ∃ n0 : ℕ, ∀ (n : ℕ), n > n0 → ∀ G : SimpleGraph (Fin n),
      (edgeCount G : ℝ) ≥ ((1 : ℝ) - 1 / (r : ℝ) + c) * (n : ℝ) ^ 2 / 2 →
        containsBalancedCompletePartite G (r + 1) p

end Audit.A2765s2
