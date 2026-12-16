import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s26

noncomputable def y2gen (k : ℕ) (lam : ℂ) (t : ℂ) : ℂ :=
  (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k / (Nat.factorial (2 * k) : ℂ)

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (y2gen k lam) 0

noncomputable def eulerNegPoly (n l : ℕ) (x lam : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((lam * Complex.exp t + 1) / 2) ^ l * Complex.exp (t * x)) 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    y2 n k lam =
      ((-1 : ℂ) ^ n * (2 : ℂ) ^ (n + k) / (Nat.factorial (2 * k) : ℂ)) *
        ∑ l ∈ Finset.range (k + 1),
          (Nat.choose k l : ℂ) * (lam ^ l)⁻¹ * eulerNegPoly n l (-(l : ℂ) / 2) (lam ^ 2)

end Audit.A3064s26
