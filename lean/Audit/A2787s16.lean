import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s16

set_option maxHeartbeats 100000 in
def denumerant75 (n : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (n / 5 + 1), if 7 ∣ n - 5 * y then 1 else 0

set_option maxHeartbeats 100000 in
noncomputable def weightedSylvester75 (lam : ℂ) (p : ℕ) : ℂ :=
  ∑ᶠ n : ℕ, if denumerant75 n ≤ p then lam ^ n * (n : ℂ) else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ 5 →
    weightedSylvester75 ζ 4 = 2512 * ζ + 2088 * ζ ^ 2 + 2739 * ζ ^ 3 + 2295 * ζ ^ 4 + 1890

end Audit.A2787s16
