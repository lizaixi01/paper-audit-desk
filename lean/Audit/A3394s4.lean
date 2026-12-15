import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s4

noncomputable def delta_F (K : Type*) [Field K] [Fintype K] (F : K → K) (a b : K) : ℕ :=
  Nat.card {x : K // F (x + a) - F x = b}

noncomputable def claim_1 : Prop :=
  ∀ (m k : ℕ) (K : Type*) [Field K] [Fintype K] [CharP K 2],
  Fintype.card K = 2^(2*m) →
  0 < m →
  0 < k →
  Nat.gcd k (2^m + 1) = 1 →
  let q : ℕ := 2^m
  let F : K → K := fun x => x^(k * (q - 1))
  let ω₀ := Nat.card {b : K // delta_F K F (1 : K) b = 0}
  let ω₂ := Nat.card {b : K // delta_F K F (1 : K) b = 2}
  let ω₄ := Nat.card {b : K // delta_F K F (1 : K) b = 4}
  let ωⱼ := Nat.card {b : K // delta_F K F (1 : K) b = (q - 2 : ℕ)}
  (∀ b : K, b ≠ 0 → b ≠ 1 → delta_F K F (1 : K) b ≤ 2) ∧
  (m % 2 = 0 →
    ω₀ = 2^(2*m-1) + 2^(m-1) - 2 ∧
    ω₂ = 2^(2*m-1) - 2^(m-1) + 1 ∧
    ωⱼ = 1) ∧
  (m % 2 = 1 →
    ω₀ = 2^(2*m-1) + 2^(m-1) - 1 ∧
    ω₂ = 2^(2*m-1) - 2^(m-1) - 1 ∧
    ω₄ = 1 ∧
    ωⱼ = 1)

end Audit.A3394s4
