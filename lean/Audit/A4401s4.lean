import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4401s4

noncomputable def f (k h : ℕ) : ℝ := (2 - (h:ℝ) / k) * ((h:ℝ) - 1) / ((k:ℝ) - 1)

def claim_1 : Prop :=
  ∀ (q k a : ℕ) (h : Fin q → ℕ) (hq : 2 ≤ q),
    (∀ i, 2 ≤ h i) → Monotone h → a ≤ h ⟨0, by omega⟩ - 1 →
    (∑ i, (h i - 1)) ≤ k - 1 →
    let D := f (k-a) (h ⟨0, by omega⟩ - a) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin q => 0 < i.val), f (k-a) (h i)
    max D (f k (a+1) + (1 - f k (a+1)) * D) ≤ ∑ i, f k (h i)

end Audit.A4401s4
