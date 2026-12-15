import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s3

def autocorrelation {N : ℕ} (s : Fin N → ℤ) (k : Fin N) : ℤ :=
  ∑ i : Fin (N - k.val), s ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩ *
    s ⟨i.val + k.val, by omega⟩

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin (2 * n - 1) → ℤ),
    (∀ i, s i = 1 ∨ s i = -1) →
    (∀ ℓ : Fin (n - 1),
      s ⟨n - 1 + (ℓ.val + 1), by omega⟩ =
        (-1 : ℤ) ^ (ℓ.val + 1) * s ⟨n - 1 - (ℓ.val + 1), by omega⟩) →
    ∀ k : Fin (2 * n - 1), Odd k.val → autocorrelation s k = 0

end Audit.A3489s3
