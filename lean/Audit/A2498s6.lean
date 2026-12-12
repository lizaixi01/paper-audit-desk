import Mathlib

set_option autoImplicit false

namespace Audit.A2498s6

def binomZ (n k : ℤ) : ℤ :=
  if 0 ≤ k then (Nat.choose n.toNat k.toNat : ℤ) else 0

def Krawtchouk (q t x m : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (t.toNat + 1),
    (-1 : ℤ) ^ j * (q - 1) ^ (t.toNat - j) *
      binomZ x (j : ℤ) * binomZ (m - x) ((t.toNat - j : ℕ) : ℤ)

def LloydPsi (q k x m : ℤ) : ℤ :=
  ∑ t ∈ Finset.range (k.toNat + 1), Krawtchouk q (t : ℤ) x m

def claim_1 : Prop :=
  ∀ q m x k : ℤ, 0 < q → 0 < m → 1 ≤ x → x ≤ m → 1 ≤ k → k ≤ m - 1 →
    |LloydPsi q k x m| ≤ (q - 1) ^ k.toNat * binomZ (m - 1) k

end Audit.A2498s6
