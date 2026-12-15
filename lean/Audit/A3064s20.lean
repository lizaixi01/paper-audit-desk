import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s20

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / ((2 * k).factorial : ℂ)) *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) * (2 * (l : ℂ) - (j : ℂ)) ^ n *
            lam ^ (2 * (l : ℤ) - (j : ℤ))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam t : ℂ), 0 < k → lam ≠ 0 →
    deriv (fun _ : ℂ => y2 n k lam) t =
      lam * y2 n k lam - lam / ((k : ℂ) * (2 * (k : ℂ) - 1)) * y2 n (k - 1) lam

end Audit.A3064s20
