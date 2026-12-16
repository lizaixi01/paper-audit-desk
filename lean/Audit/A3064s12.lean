import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s12

noncomputable def y2Full (n k : Nat) (lam : ℂ) : ℂ :=
  iteratedDeriv n
    (fun t : ℂ => (1 / ((Nat.factorial (2 * k) : ℂ))) * (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k)
    0

noncomputable def y2 (n k : Nat) : ℂ :=
  y2Full n k 1

def claim_1 : Prop :=
  ∀ n k : Nat,
    y2 n k =
      (1 / ((Nat.factorial (2 * k) : ℂ))) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
            ∑ l ∈ Finset.range (j + 1),
              (Nat.choose j l : ℂ) * ((2 * (l : ℂ) - (j : ℂ)) ^ n)

end Audit.A3064s12
