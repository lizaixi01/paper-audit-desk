import Mathlib

set_option autoImplicit false

namespace Audit.A2495s8

def cyclotomicCoset (m i : ℕ) : Set ℕ :=
  {y | ∃ s : ℕ, y = (i * 3 ^ s) % (3 ^ m - 1)}

def claim_1 : Prop :=
  ∀ m h e : ℕ, Nat.Prime m → 5 ≤ m → 0 < h → 0 ≤ h → h ≤ m - 1 →
    ((m ≠ 5 ∧ Int.ModEq (m : ℤ) (2 * (h : ℤ)) 3 ∧ (h : ℚ) = ((m : ℚ) + 3) / 2) ∨
    (Int.ModEq (m : ℤ) (2 * (h : ℤ)) (-3) ∧ (h : ℚ) = ((m : ℚ) - 3) / 2) ∨
    (Int.ModEq 3 (m : ℤ) 2 ∧ Int.ModEq (m : ℤ) (3 * (h : ℤ)) 1 ∧ (h : ℚ) = ((m : ℚ) + 1) / 3)) →
    e = (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1 →
    e ∉ cyclotomicCoset m 1 ∧ Nat.card ↥(cyclotomicCoset m e) = m

end Audit.A2495s8
