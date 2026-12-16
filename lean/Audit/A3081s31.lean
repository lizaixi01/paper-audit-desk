import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s31

/-- The interval [j] = {1, ..., j}. -/
def intervalN (j : ℕ) : Finset ℕ := Finset.Icc 1 j

/-- X_j = |F₂ \ [j]| - |F₂ ∩ [j]|. -/
def Xfn (F : Finset ℕ) (j : ℕ) : ℤ :=
  ((F \ intervalN j).card : ℤ) - ((F ∩ intervalN j).card : ℤ)

def claim_1 : Prop :=
  ∀ (n r κ : ℕ) (F₂ : Finset ℕ),
    1 ≤ r →
    2 * r ≤ n →
    F₂ ⊆ intervalN n →
    F₂.card = r →
    (1 : ℕ) ∉ F₂ →
    (F₂ ∩ intervalN (2 * κ)).card = κ →
    (∀ k, κ < k → (F₂ ∩ intervalN (2 * k)).card ≠ k) →
    Xfn F₂ (2 * κ) = 0 ∧
    0 < Xfn F₂ n ∧
    ∀ j, j + 1 ≤ n → |Xfn F₂ j - Xfn F₂ (j + 1)| = 1

end Audit.A3081s31
