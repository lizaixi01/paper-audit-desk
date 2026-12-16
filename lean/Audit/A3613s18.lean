import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s18

noncomputable def indepSetsCard (V : Type) (G : SimpleGraph V) : ℕ :=
  Nat.card { s : Set V // ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b }

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, ∃ d₀ : ℕ,
    0 ≤ C ∧ 0 < d₀ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (N d : ℕ),
        Nat.card V = N →
        (∀ v : V, Nat.card (G.neighborSet v) = d) →
        d₀ ≤ d →
        (indepSetsCard V G : ℝ) ≤
          (2 : ℝ) ^ (((1 / 2 : ℝ) + C * (d : ℝ) ^ ((-0.1 : ℝ))) * (N : ℝ))

end Audit.A3613s18
