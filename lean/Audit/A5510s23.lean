import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510s23

-- Example 4.9. For positive n the support is [-n,0] and the core is {0}.
noncomputable def uExp (n : ℕ) (x : ℝ) : ℝ :=
  if -(n : ℝ) ≤ x ∧ x ≤ 0 then Real.exp x else 0

noncomputable def leftExp (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then uExp n x else 1

noncomputable def rightExp (n : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then 1 else uExp n x

noncomputable def lukRes (a b : ℝ) : ℝ := min 1 (1 - a + b)

noncomputable def orderExp (m k : ℕ) : ℝ :=
  ⨅ x : ℝ, min (lukRes (leftExp k x) (leftExp m x))
    (lukRes (rightExp m x) (rightExp k x))

noncomputable def similarityExp (m k : ℕ) : ℝ :=
  min (orderExp m k) (orderExp k m)

-- As printed, general positive indices include the diagonal m = k.
def claim_1 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k →
    similarityExp m k = 1 - Real.exp (-(min m k : ℕ) : ℝ)

end Audit.A5510s23
