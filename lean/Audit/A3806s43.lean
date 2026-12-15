import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s43

def claim_1 : Prop :=
  ∀ (k r ℓ : ℕ) (s t : Fin (ℓ + 1) → ℕ),
    0 < r →
    (∀ i : Fin (ℓ + 1), t i ≤ r) →
    (∑ i : Fin (ℓ + 1), t i = k) →
    (∀ i : Fin ℓ, s (i.castSucc) ≥ t (i.castSucc) + 1) →
    (1 ≤ t (Fin.last ℓ)) →
    (s (Fin.last ℓ) ≥ t (Fin.last ℓ)) →
    (ℓ ≥ ⌈(k : ℚ) / r⌉.toNat) →
    (∑ i : Fin (ℓ + 1), s i ≥
        ∑ i : Fin ℓ, (t (i.castSucc) + 1) + t (Fin.last ℓ))
      ∧
    (∑ i : Fin (ℓ + 1), s i ≥ k + ℓ - 2)
      ∧
    (∑ i : Fin (ℓ + 1), s i ≥ k + ⌈(k : ℚ) / r⌉.toNat - 2)

end Audit.A3806s43
