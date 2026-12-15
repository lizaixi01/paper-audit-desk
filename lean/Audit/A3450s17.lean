import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s17

open Set

noncomputable def inner (X : Type) [Fintype X] (f g : X → ℝ) : ℝ :=
  (∑ x : X, f x * g x) / (Fintype.card X : ℝ)

def claim_1 : Prop := ∀ (X : Type) [Fintype X] (Γ Δ : Set (X → ℝ)),
  IsClosed Γ → IsClosed Δ →
  (∀ f ∈ Γ, (fun x => - f x) ∈ Γ) →
  (∀ g ∈ Δ, (fun x => - g x) ∈ Δ) →
  ((∀ ν : X → ℝ,
      sSup ((fun φ => |inner X ν φ|) '' Γ) ≤
      sSup ((fun ψ => |inner X ν ψ|) '' Δ)) ↔
   Γ ⊆ convexHull ℝ Δ)

end Audit.A3450s17
