import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s10

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (M : ℝ),
      ∀ (X : Type) [Fintype X] (Ψ : Set (X → ℝ)),
        (∀ φ ∈ Ψ, ∀ x : X, -2 ≤ φ x ∧ φ x ≤ 2) →
        ∀ (r : ℕ) (hr : 0 < r) (ψ : Fin r → (X → ℝ)),
          (∀ i, ψ i ∈ convexHull ℝ Ψ) →
          ∃ ω : X → ℝ,
            (∃ σ ∈ convexHull ℝ
                {f : X → ℝ | ∃ (j : ℕ) (_ : j ≤ d) (φ : Fin j → (X → ℝ)),
                  (∀ i, φ i ∈ Ψ) ∧ (f = ∏ i, φ i ∨ f = -∏ i, φ i)},
              ω = M • σ) ∧
            ∀ x : X, |max (⨆ i, ψ i x) 0 - ω x| < ε

end Audit.A3450s10
