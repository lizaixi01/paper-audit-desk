import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s10

noncomputable def posPart {X : Type*} (f : X → ℝ) : X → ℝ := fun x => max (f x) 0

noncomputable def maxFun {X : Type*} {r : ℕ} (ψ : Fin r → (X → ℝ)) : X → ℝ :=
  fun x => ⨆ i : Fin r, ψ i x

def prodSet {X : Type*} (Ψ : Set (X → ℝ)) (d : ℕ) : Set (X → ℝ) :=
  {ω | ∃ (j : ℕ) (φ : Fin j → (X → ℝ)), j ≤ d ∧ (∀ i, φ i ∈ Ψ) ∧
       (ω = (∏ i, φ i) ∨ ω = -(∏ i, φ i))}

noncomputable def supNorm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  ⨆ x : X, |f x|

def claim_1 : Prop :=
  ∀ ε > (0 : ℝ), ∃ (d : ℕ) (M : ℝ),
    ∀ (X : Type*) [Fintype X] (Ψ : Set (X → ℝ)),
      (∀ ψ ∈ Ψ, ∀ x, -2 ≤ ψ x ∧ ψ x ≤ 2) →
      ∀ (r : ℕ), 1 ≤ r → ∀ (ψ : Fin r → (X → ℝ)),
        (∀ i, ψ i ∈ convexHull ℝ Ψ) →
        ∃ ω : X → ℝ,
          (∃ τ ∈ convexHull ℝ (prodSet Ψ d), ω = M • τ) ∧
          supNorm (posPart (maxFun ψ) - ω) < ε

end Audit.A3450s10
