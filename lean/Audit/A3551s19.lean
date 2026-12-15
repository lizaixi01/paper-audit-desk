import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s19

def edgeNbhd (n : ℕ) (A : Finset (Finset (Fin n))) (s : Finset (Fin n)) : ℕ :=
  ((A.filter (fun e => s ⊆ e)).image (fun e => e \ s)).card

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧
    ∀ (D n : ℕ) (A : Finset (Finset (Fin n))),
      (∀ e ∈ A, e.card = k) →
      (∀ x : Fin n,
        (1 - b) * (D : ℝ) ≤ (edgeNbhd n A {x} : ℝ) ∧
        (edgeNbhd n A {x} : ℝ) ≤ (1 + b) * (D : ℝ)) →
      (∀ x y : Fin n, x ≠ y → (edgeNbhd n A {x, y} : ℝ) < b * (D : ℝ)) →
      ∃ M : Finset (Finset (Fin n)),
        M ⊆ A ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
        (n : ℝ) - ((M.biUnion (fun e => e)).card : ℝ) ≤ a * (n : ℝ)

end Audit.A3551s19
