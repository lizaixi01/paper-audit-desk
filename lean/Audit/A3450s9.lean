import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s9

def prodSet (X : Type) (Ψ : Set (X → ℝ)) (d : ℕ) : Set (X → ℝ) :=
  { f : X → ℝ |
      ∃ (j : ℕ), 1 ≤ j ∧ j ≤ d ∧
        ∃ φ : Fin j → (X → ℝ),
          (∀ i : Fin j, φ i ∈ Ψ) ∧
            (f = (fun x : X => (Finset.univ : Finset (Fin j)).prod (fun i : Fin j => φ i x)) ∨
             f = (fun x : X => -((Finset.univ : Finset (Fin j)).prod (fun i : Fin j => φ i x)))) }

def claim_1 : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ (d : ℕ) (M : ℝ),
      ∀ (X : Type) [Fintype X] (Ψ : Set (X → ℝ)),
        (∀ φ ∈ Ψ, ∀ x : X, -2 ≤ φ x ∧ φ x ≤ 2) →
        ∀ ψ ∈ convexHull ℝ Ψ,
          ∃ ω : X → ℝ,
            (∃ y ∈ convexHull ℝ (prodSet X Ψ d), ω = M • y) ∧
            ‖(fun x : X => max (ψ x) 0) - ω‖ < ε

end Audit.A3450s9
