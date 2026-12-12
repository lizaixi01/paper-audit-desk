import Mathlib

set_option autoImplicit false

namespace Audit.A2495s2

def cyclotomicCoset (p m i : ℕ) : Finset ℕ :=
  Finset.image (fun s => (i * p ^ s) % (p ^ m - 1)) (Finset.range (p ^ m))

def ellSize (p m i : ℕ) : ℕ :=
  (cyclotomicCoset p m i).card

def claim_1 : Prop :=
  ∀ (p m : ℕ) (i : ℤ), Nat.Prime p → 0 < m → 0 ≤ i → i ≤ ((p : ℤ) ^ m - 1) - 1 → ellSize p m i.toNat ∣ m

end Audit.A2495s2
