import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s7

noncomputable def pochhammer (a : ℂ) (n : ℕ) : ℂ :=
  Finset.prod (Finset.range n) (fun k => a + (k : ℂ))

noncomputable def hgf21 (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    (pochhammer (1 / 4 : ℂ) n * pochhammer (-1 / 4 : ℂ) n) /
      ((pochhammer (1 : ℂ) n) * (Nat.factorial n : ℂ)) * z ^ n

noncomputable def pBcc (z : ℂ) : ℂ :=
  (hgf21 (z ^ 2)) ^ 2

def claim_1 : Prop :=
  ∀ z : ℂ, dist z 0 < 1 → pBcc z = (hgf21 (z ^ 2)) ^ 2

end Audit.A3420s7
