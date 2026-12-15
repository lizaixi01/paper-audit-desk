import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s7

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (Nat.factorial k : ℂ)) *
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ lam : ℂ,
    deriv (fun l => y1 n k l) lam =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * y1 j (k - 1) lam

end Audit.A3064s7
