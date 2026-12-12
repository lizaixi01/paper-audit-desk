import Mathlib

set_option autoImplicit false

namespace Audit.A2424s2

noncomputable def descProd (u : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (u - (i : ℝ))

noncomputable def genBinom (u : ℝ) (k : ℕ) : ℝ :=
  descProd u k / ((Nat.factorial k : ℝ))

noncomputable def uOf (x : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * x)) / 2

noncomputable def fOf (t : ℕ) (x : ℝ) : ℝ :=
  if uOf x < (t : ℝ) - 2 then 0 else genBinom (uOf x) (t - 1)

noncomputable def derivBracket (t : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (t - 1), ∏ i ∈ (Finset.range (t - 1)).erase j, (u - (i : ℝ))

def claim_1 : Prop :=
  ∀ (t : ℕ) (x : ℝ), 4 ≤ t → genBinom ((t : ℝ) - 2) 2 < x →
    deriv (fOf t) x = deriv uOf x * derivBracket t (uOf x)

end Audit.A2424s2
