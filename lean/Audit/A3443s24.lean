import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s24

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (s m : ℕ) (hs : 0 < s) (hm : 0 < m),
  ∀ (N : ℕ) (hN : 0 < N) (hN' : N ∣ (p ^ (s * m)) - 1),
  let q := p ^ s
  let r := p ^ (s * m)
  let n := (r - 1) / N
  let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
  let m₀ := orderOf (q : ZMod n)
  (∀ (w : ℕ),
    (∃ (β : ZMod r),
      β ≠ 0 ∧
      w = (Finset.univ.filter (fun j : Fin n =>
        (∑ i : Fin s, (β : ZMod r) ^ (r / p ^ (s * i)) *
          (β : ZMod r) ^ (N * (j : ℕ)) : ZMod r) ≠ 0)).card) →
    (q - 1 : ℝ) * ⌈((r : ℝ) - ⌊((N₁ - 1 : ℝ) * Real.sqrt (r : ℝ))⌋) / ((q : ℝ) * (N : ℝ))⌉ ≤ (w : ℝ) ∧
    (w : ℝ) ≤ (q - 1 : ℝ) * ⌊((r : ℝ) + ⌊((N₁ - 1 : ℝ) * Real.sqrt (r : ℝ))⌋) / ((q : ℝ) * (N : ℝ))⌋) ∧
  (N₁ * (N₁ - 1) < r → m₀ = m)

end Audit.A3443s24
