import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s14

/-- Number of edges of colour k in an edge-colouring c of K_n, where the edge
{i,j} with i<j is coloured c i j. -/
def countColour (n : ℕ) (c : Fin n → Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ c p.1 p.2 = k)).card

def claim_1 : Prop :=
  ∀ n : ℕ,
    ∀ c : Fin n → Fin n → ℕ,
      (∀ k : ℕ, (countColour n c k : ℝ) ≤ (n : ℝ) / 2 - 1) →
      ∃ k : ℕ,
        ∃ f : Fin n → Fin n,
          Function.Injective f ∧
          ∀ i : ℕ, ∀ h₁ : i < n, ∀ h₂ : i + 1 < n,
            c (f ⟨i, h₁⟩) (f ⟨i + 1, h₂⟩) = k

end Audit.A2924s14
