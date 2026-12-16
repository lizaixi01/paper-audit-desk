import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s1

def C (N : ℕ) (s : Fin N → ℤ) (k : ℕ) (hk : k < N) : ℤ :=
  ∑ i : Fin (N - k), s ⟨i.val, by omega⟩ * s ⟨i.val + k, by omega⟩

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Fin N → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (k : ℕ) (hk : k < N),
    (C N s k hk).natAbs ≥ (N - k) % 2

end Audit.A3489s1
