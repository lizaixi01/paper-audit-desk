import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s16

open scoped BigOperators

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)

noncomputable def symmFactor (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.range (n + 1), i ^ (p.parts.count i) * Nat.factorial (p.parts.count i)

noncomputable def sqCount (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ({γ : PermN n | (γ * γ).cycleType = p.parts} : Set (PermN n)).ncard

noncomputable def pairCount (n : ℕ) : ℕ :=
  ({x : PermN n × PermN n |
      x.1 * x.1 * x.2 * (x.1 * x.1)⁻¹ * x.2⁻¹ = 1} :
      Set (PermN n × PermN n)).ncard

def claim_1 : Prop := ∀ n : ℕ,
  (pairCount n : ℚ)
    = (Nat.factorial n : ℚ)⁻¹ * ∑ p : Nat.Partition n,
        ((sqCount n p) * (symmFactor n p) : ℚ)

end Audit.A3132s16
