import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s10

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (lam * Complex.exp t + 1) ^ k / (k.factorial : ℂ)) 0

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n
    (fun t : ℂ =>
      (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k /
        ((2 * k).factorial : ℂ))
    0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2 n k lam =
      (k.factorial : ℂ) / ((2 * k).factorial : ℂ) *
        ∑ j ∈ Finset.range (k + 1),
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (n - l) * (n.choose l : ℂ) *
              y1 l j lam * y1 (n - l) (k - j) lam⁻¹

end Audit.A3064s10
