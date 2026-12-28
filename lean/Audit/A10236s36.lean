import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s36

noncomputable def itrrsFinalSize (δ : ℝ) (k p : ℕ) : ℕ :=
  Nat.floor (δ ^ k * (p : ℝ))

def claim_1 : Prop :=
  ∀ (n p k : ℕ) (δ : ℝ),
    0 < n →
    n < p →
    0 < k →
    0 < δ →
    δ < 1 →
    let d : ℕ := itrrsFinalSize δ k p;
    d < n →
    n ≤ itrrsFinalSize δ (k - 1) p →
    ((fun m : ℕ => m - 1)^[p - d] p = d ∧
      ∀ j : ℕ, (fun m : ℕ => m - 1)^[j] p = d → p - d ≤ j)

end Audit.A10236s36
