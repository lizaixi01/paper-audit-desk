import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10337

noncomputable def psi (t : ℝ) : ℝ := Int.fract t - 1 / 2

-- [REPAIR] IMPLICIT_GUARD: d and ℓ are positive integer convolution indices.
-- Both are at most d²ℓ, so these finite ranges include every admissible pair.
noncomputable def mobiusPairs (D : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊2 * D⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * D⌋₊)).filter
    (fun p => D < ((p.1 ^ 2 * p.2 : ℕ) : ℝ) ∧ ((p.1 ^ 2 * p.2 : ℕ) : ℝ) ≤ 2 * D)

noncomputable def mobiusSum (x D δ : ℝ) : ℝ :=
  ∑ p ∈ mobiusPairs D, (ArithmeticFunction.moebius p.1 : ℝ) *
    psi (x / (((p.1 ^ 2 * p.2 : ℕ) : ℝ) + δ))

-- [REPAIR] IMPLICIT_GUARD: the sum uses all positive integer pairs (d, ℓ) from the Dirichlet convolution.
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x D δ : ℝ,
    3 ≤ x → 1 ≤ D → D ≤ x ^ (8 / 11 : ℝ) → 0 ≤ δ → δ ≤ 1 / ε →
      |mobiusSum x D δ| ≤ C * ((x * D^3) ^ (1 / 7 : ℝ) + (x * D^2) ^ (1 / 6 : ℝ)) * x ^ ε

end Audit.A10337
