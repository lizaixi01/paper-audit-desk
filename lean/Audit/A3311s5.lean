import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s5

noncomputable def chiS (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, x ^ p.1 * y ^ p.2

noncomputable def dX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun x' : ℝ => chiS S x' y) x

noncomputable def dY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun y' : ℝ => chiS S x y') y

noncomputable def dXX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun x' : ℝ => deriv (fun x'' : ℝ => chiS S x'' y) x') x

noncomputable def dYY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun y' : ℝ => deriv (fun y'' : ℝ => chiS S x y'') y') y

noncomputable def dXY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun x' : ℝ => deriv (fun y' : ℝ => chiS S x' y') y) x

noncomputable def cVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  dXY S x y / Real.sqrt (dXX S x y * dYY S x y)

noncomputable def rhoVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  chiS S x y

noncomputable def meanX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  (∑ p ∈ S, (p.1 : ℝ) * x ^ p.1 * y ^ p.2) / chiS S x y

noncomputable def meanY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  (∑ p ∈ S, (p.2 : ℝ) * x ^ p.1 * y ^ p.2) / chiS S x y

noncomputable def secondXX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  (∑ p ∈ S, (p.1 : ℝ) ^ 2 * x ^ p.1 * y ^ p.2) / chiS S x y

noncomputable def secondXY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  (∑ p ∈ S, (p.1 : ℝ) * (p.2 : ℝ) * x ^ p.1 * y ^ p.2) / chiS S x y

noncomputable def secondYY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  (∑ p ∈ S, (p.2 : ℝ) ^ 2 * x ^ p.1 * y ^ p.2) / chiS S x y

noncomputable def varX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  secondXX S x y - (meanX S x y) ^ 2

noncomputable def varY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  secondYY S x y - (meanY S x y) ^ 2

noncomputable def covXY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  secondXY S x y - meanX S x y * meanY S x y

noncomputable def covY (S : Finset (ℤ × ℤ)) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![varX S x y, covXY S x y], ![covXY S x y, varY S x y]]

noncomputable def expW1W2 (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  secondXY S x y / (Real.sqrt (varX S x y) * Real.sqrt (varY S x y))

def claim_1 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (x₀ y₀ : ℝ),
    0 < x₀ →
    0 < y₀ →
    (∀ p ∈ S,
      (p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) ∧
      (p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
      p ≠ (0, 0)) →
    ¬ ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ p ∈ S, 0 ≤ u * (p.1 : ℝ) + v * (p.2 : ℝ) →
    dX S x₀ y₀ = 0 →
    dY S x₀ y₀ = 0 →
    0 < dXX S x₀ y₀ →
    0 < dYY S x₀ y₀ →
    chiS S x₀ y₀ ≠ 0 →
    covY S x₀ y₀ =
      (1 / chiS S x₀ y₀) •
        ![![x₀ ^ 2 * dXX S x₀ y₀, x₀ * y₀ * dXY S x₀ y₀],
           ![x₀ * y₀ * dXY S x₀ y₀, y₀ ^ 2 * dYY S x₀ y₀]] ∧
    expW1W2 S x₀ y₀ = cVal S x₀ y₀

end Audit.A3311s5
