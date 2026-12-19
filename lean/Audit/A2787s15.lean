import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s15

set_option maxHeartbeats 100000 in
def denumerant75 (n : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (n / 5 + 1), if 7 ∣ n - 5 * y then 1 else 0

set_option maxHeartbeats 100000 in
noncomputable def weightedSylvester75 (lam : ℂ) (p : ℕ) : ℂ :=
  ∑ᶠ n : ℕ, if denumerant75 n ≤ p then lam ^ n * (n : ℂ) else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ 5 →
    weightedSylvester75 ζ 3 = 1525 * ζ + 1199 * ζ ^ 2 + 1703 * ζ ^ 3 + 1357 * ζ ^ 4 + 1050

end Audit.A2787s15
