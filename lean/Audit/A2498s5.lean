import Mathlib

set_option autoImplicit false

namespace Audit.A2498s5

def krawtchouk (q t x m : ℕ) : ℤ := Finset.sum (Finset.range (t + 1)) (fun j => (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ))
def claim_1 : Prop := ∀ (q m x t : ℕ), 0 < m → 0 < q → x ≤ m → t ≤ m → |krawtchouk q t x m| ≤ ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ)

end Audit.A2498s5
