import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s14

open Classical

noncomputable def canonicalCharacter (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (x : K) : ℂ :=
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      (((Algebra.trace (ZMod p) K x : ZMod p).val : ℂ) / (p : ℂ)))

noncomputable def cyclotomicClass (K : Type*) [Field K] [Fintype K]
    (α : Kˣ) (N i j : ℕ) : K :=
  ((α ^ i * α ^ (N * j) : Kˣ) : K)

noncomputable def periodClass (K : Type*) [Field K] [Fintype K]
    (α : Kˣ) (N i : ℕ) (r : ℕ) : Finset K :=
  Finset.image (cyclotomicClass K α N i) (Finset.range ((r - 1) / N))

noncomputable def gaussianPeriod (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (α : Kˣ) (N i : ℕ) (r : ℕ) : ℂ :=
  ∑ x ∈ periodClass K α N i r, canonicalCharacter K p x

def claim_1 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m) (_hN : 1 < N)
    (_hdiv : N ∣ p ^ (s * m) - 1)
    (K : Type*) [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) K]
    (_hcard : Fintype.card K = p ^ (s * m))
    (α : Kˣ) (_hprim : ∀ x : Kˣ, x ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := p ^ (s * m)
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    ∀ i : ℕ, i ≤ N₁ - 1 →
      ∃ z : ℤ,
        gaussianPeriod K p α N₁ i r = (z : ℂ) ∧
        (q : ℤ) ∣ (N₁ : ℤ) * z + 1 ∧
        ‖gaussianPeriod K p α N₁ i r + 1 / (N₁ : ℂ)‖ ≤
          (((⌊(((N₁ : ℝ) - 1) * Real.sqrt (r : ℝ)) / (N₁ : ℝ)⌋ : ℤ) : ℝ))

end Audit.A3443s14
