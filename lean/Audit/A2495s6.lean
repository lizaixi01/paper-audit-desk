import Mathlib

set_option autoImplicit false

namespace Audit.A2495s6

open Polynomial

def cyclotomicCoset (m i : ℕ) : Set ℕ :=
  {y | ∃ s : ℕ, y = (i * 3 ^ s) % (3 ^ m - 1)}

def claim_1 : Prop :=
  let m : ℕ := 5
  let h : ℕ := m - 1
  let e : ℕ := (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  m = 5 ∧ h = m - 1 ∧ h = 4 ∧ e = (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1 ∧ e = 122 ∧
  e ∉ cyclotomicCoset m 1 ∧ (cyclotomicCoset m e).ncard = m ∧
  ((X + 1) ^ e + X ^ e + 1 : Polynomial (ZMod 3)) =
    (X - 1) ^ 2 * (X ^ 5 + X ^ 2 + X - 1) ^ 2 * (X ^ 5 + X ^ 3 + X ^ 2 - 1) ^ 2 *
    (X ^ 5 - X ^ 3 + X ^ 2 - X - 1) ^ 2 * (X ^ 5 - X ^ 3 - X ^ 2 - 1) ^ 2 *
    (X ^ 5 + X ^ 4 + X - 1) ^ 2 * (X ^ 5 + X ^ 4 + X ^ 2 - X - 1) ^ 2 *
    (X ^ 5 + X ^ 4 - X ^ 3 - X - 1) ^ 2 * (X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - 1) ^ 2 *
    (X ^ 5 - X ^ 4 - X - 1) ^ 2 * (X ^ 5 - X ^ 4 - X ^ 2 + X - 1) ^ 2 *
    (X ^ 5 - X ^ 4 + X ^ 3 + X - 1) ^ 2 * (X ^ 5 - X ^ 4 - X ^ 3 - 1) ^ 2 ∧
  ({x : GaloisField 3 m | (x + 1) ^ e + x ^ e + 1 = 0}).ncard = 122 ∧
  ¬ (∀ x : GaloisField 3 m, (x + 1) ^ e + x ^ e + 1 = 0 ↔ x = 1)

end Audit.A2495s6
