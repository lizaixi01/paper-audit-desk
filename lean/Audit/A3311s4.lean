import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s4

noncomputable def chi (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, x ^ p.1 * y ^ p.2

noncomputable def dchi_dx (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2

noncomputable def dchi_dy (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1)

noncomputable def prob (S : Finset (ℤ × ℤ)) (x y : ℝ) (p : ℤ × ℤ) : ℝ :=
  x ^ p.1 * y ^ p.2 / chi S x y

noncomputable def E_Y1 (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, prob S x y p * (p.1 : ℝ)

noncomputable def E_Y2 (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, prob S x y p * (p.2 : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (x₀ y₀ : ℝ),
    0 < x₀ →
    0 < y₀ →
    chi S x₀ y₀ ≠ 0 →
    E_Y1 S x₀ y₀ = x₀ / chi S x₀ y₀ * dchi_dx S x₀ y₀ ∧
    E_Y2 S x₀ y₀ = y₀ / chi S x₀ y₀ * dchi_dy S x₀ y₀

end Audit.A3311s4
