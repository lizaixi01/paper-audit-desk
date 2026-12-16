import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s15

noncomputable def adjP (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

noncomputable def degMatP (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then if i.val = 0 ∨ i.val = n - 1 then 1 else 2 else 0

noncomputable def AalphaP (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => α * degMatP n i j + (1 - α) * adjP n i j

noncomputable def specRadSym (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ (x : Fin n → ℝ) (hx : ∑ i, x i ^ 2 = 1), ∑ i, x i * (A.mulVec x) i

noncomputable def lowerBoundPn (n : ℕ) (α : ℝ) : ℝ :=
  if α ≤ 1 / 2 then
    2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
  else
    2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) - 2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1))

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : n ≥ 2) (α : ℝ),
    (0 ≤ α ∧ α ≤ 1) →
    specRadSym n (AalphaP n α) ≥ lowerBoundPn n α ∧
    (specRadSym n (AalphaP n α) = lowerBoundPn n α ↔ α = 1 / 2)

end Audit.A2192s15
