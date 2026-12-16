import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s17

noncomputable def innerAvg (X : Type) [Fintype X] (f g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x * g x

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] (Γ Δ : Set (X → ℝ)),
    IsClosed Γ → IsClosed Δ →
    (∀ f ∈ Γ, -f ∈ Γ) → (∀ f ∈ Δ, -f ∈ Δ) →
    ((∀ ν : X → ℝ,
        sSup ((fun φ => |innerAvg X ν φ|) '' Γ) ≤
          sSup ((fun ψ => |innerAvg X ν ψ|) '' Δ)) ↔
      Γ ⊆ convexHull ℝ Δ)

end Audit.A3450s17
