import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s6

noncomputable def chiVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, x ^ p.1 * y ^ p.2

noncomputable def chiX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2

noncomputable def chiY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, x ^ p.1 * (p.2 : ℝ) * y ^ (p.2 - 1)

noncomputable def chiXX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, (p.1 : ℝ) * ((p.1 : ℝ) - 1) * x ^ (p.1 - 2) * y ^ p.2

noncomputable def chiYY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, x ^ p.1 * (p.2 : ℝ) * ((p.2 : ℝ) - 1) * y ^ (p.2 - 2)

noncomputable def chiXY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, (p.1 : ℝ) * (p.2 : ℝ) * x ^ (p.1 - 1) * y ^ (p.2 - 1)

noncomputable def notContainedInHalfPlane (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a b : ℝ, ¬ (a = 0 ∧ b = 0) →
    (∃ p ∈ S, a * (p.1 : ℝ) + b * (p.2 : ℝ) < 0) ∧
    (∃ p ∈ S, 0 < a * (p.1 : ℝ) + b * (p.2 : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S,
      (p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) ∧
      (p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1)) →
    notContainedInHalfPlane S →
    ∃ x0 y0 : ℝ, 0 < x0 ∧ 0 < y0 ∧
      chiX S x0 y0 = 0 ∧ chiY S x0 y0 = 0 ∧
      (∀ x y : ℝ, 0 < x → 0 < y → chiX S x y = 0 → chiY S x y = 0 → x = x0 ∧ y = y0) ∧
      ∃ ρ c α : ℝ,
        ρ = chiVal S x0 y0 ∧
        c = chiXY S x0 y0 / Real.sqrt (chiXX S x0 y0 * chiYY S x0 y0) ∧
        α = -1 - Real.pi / Real.arccos (-c)

end Audit.A3311s6
