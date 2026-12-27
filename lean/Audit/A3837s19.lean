import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s19

noncomputable def auxQ (x y t : ℝ) : ℝ :=
  1 + t / (x + y - 1) * Real.log t

noncomputable def auxC (x y : ℝ) : ℝ :=
  (x + y) / 2

noncomputable def auxP (x y a : ℝ) : ℝ :=
  Real.log (auxQ x y (auxC x y - a)) + Real.log (auxQ x y (auxC x y + a))

noncomputable def auxNum (x y a : ℝ) : ℝ :=
  (auxC x y - a - 1) * Real.log (auxC x y + a)
    - Real.log (auxC x y - a) * (auxC x y + a - 1)
    - 2 * a * Real.log (auxC x y + a) * Real.log (auxC x y - a)

noncomputable def auxDen (x y a : ℝ) : ℝ :=
  ((auxC x y - a) * Real.log (auxC x y - a) + 2 * auxC x y - 1)
    * ((auxC x y + a) * Real.log (auxC x y + a) + 2 * auxC x y - 1)

noncomputable def auxGamma (x y a : ℝ) : ℝ :=
  (auxC x y - a - 1) * Real.log (auxC x y + a)
    - (auxC x y + a - 1) * Real.log (auxC x y - a)

noncomputable def auxGammaSecondFormula (x y a : ℝ) : ℝ :=
  2 * a * (5 * (auxC x y) ^ 2 - a ^ 2 - 2 * auxC x y)
    / ((auxC x y + a) ^ 2 * (auxC x y - a) ^ 2)

noncomputable def auxR (x y : ℝ) : ℝ :=
  auxQ x y x * auxQ x y y - (1 + Real.log (x + y - 1))

def claim_1 : Prop :=
  ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
    (1 ≤ auxC x y ∧
     |x - y| / 2 ≤ auxC x y - 1 ∧
     (∀ a : ℝ, 0 ≤ a → a ≤ auxC x y - 1 →
       deriv (auxP x y) a = auxNum x y a / auxDen x y a) ∧
     (∀ a : ℝ, 0 ≤ a → a ≤ auxC x y - 1 →
       0 < auxDen x y a) ∧
     (∀ a : ℝ, 0 < a → a ≤ auxC x y - 1 →
       auxNum x y a ≤ auxGamma x y a) ∧
     (∀ a : ℝ, 0 < a → a ≤ auxC x y - 1 →
       (auxC x y) ^ 2 > a ^ 2 ∧
       auxC x y ≤ (auxC x y) ^ 2 ∧
       deriv (deriv (auxGamma x y)) a = auxGammaSecondFormula x y a ∧
       0 < auxGammaSecondFormula x y a) ∧
     (auxGamma x y 0 = 0) ∧
     (auxGamma x y (auxC x y - 1) = 0) ∧
     (∀ a : ℝ, 0 ≤ a → a ≤ auxC x y - 1 →
       auxGamma x y a ≤ 0) ∧
     (∀ a : ℝ, 0 ≤ a → a ≤ auxC x y - 1 →
       deriv (auxP x y) a ≤ 0) ∧
     0 ≤ auxR x y)

end Audit.A3837s19
