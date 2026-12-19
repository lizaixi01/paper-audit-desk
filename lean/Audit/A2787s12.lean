import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s12

set_option maxHeartbeats 100000 in
def denumerant75 (n : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (n / 5 + 1), if 7 ∣ n - 5 * y then 1 else 0

set_option maxHeartbeats 100000 in
noncomputable def weightedSylvester75 (lam : ℂ) (p : ℕ) : ℂ :=
  ∑ᶠ n : ℕ, if denumerant75 n ≤ p then lam ^ n * (n : ℂ) else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ 5 →
    weightedSylvester75 ζ 0 = 34 * ζ + 2 * ζ ^ 2 + 65 * ζ ^ 3 + 13 * ζ ^ 4

end Audit.A2787s12
