import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s8

noncomputable def meanProduct {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  ((Fintype.card X : ℝ)⁻¹) * Finset.univ.sum (fun x : X => f x * g x)

noncomputable def phiNorm {X : Type} [Fintype X] (Φ : Set (X → ℝ)) (f : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ φ ∈ Φ, r = |meanProduct f φ|}

noncomputable def phiDualNorm {X : Type} [Fintype X] (Φ : Set (X → ℝ)) (ψ : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, phiNorm Φ f ≤ 1 ∧ r = |meanProduct f ψ|}

def boundedRealFamily {X : Type} (Φ : Set (X → ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ Φ, ∀ x : X, |φ x| ≤ C

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (Φ : Set (X → ℝ)) (ψ : X → ℝ),
    boundedRealFamily Φ →
    Submodule.span ℝ Φ = ⊤ →
    (phiDualNorm Φ ψ ≤ 1 ↔
      ψ ∈ closure (convexHull ℝ (Φ ∪ Set.image (fun φ : X → ℝ => -φ) Φ)))

end Audit.A3450s8
