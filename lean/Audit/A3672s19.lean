import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s19

abbrev AdjMat (n : ℕ) :=
  { A : Fin n → Fin n → Bool // (∀ i, A i i = false) ∧ ∀ i j, A i j = A j i }

noncomputable def entryAdj (n : ℕ) (i j : Fin n) (A : AdjMat n) : ℝ :=
  if A.1 i j then 1 else 0

noncomputable def expectedAdj (n : ℕ) (X : AdjMat n → ℝ) : ℝ :=
  (∑ A, X A) / (Fintype.card (AdjMat n) : ℝ)

noncomputable def varianceAdj (n : ℕ) (X : AdjMat n → ℝ) : ℝ :=
  expectedAdj n (fun A => (X A - expectedAdj n X) ^ 2)

noncomputable def sigmaVal : ℝ := 1 / 2

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (i j : Fin n) (k : ℕ),
    1 ≤ i.val + 1 → i.val + 1 < j.val + 1 → j.val + 1 ≤ n → 1 ≤ k →
    expectedAdj n (entryAdj n i j) = 1 / 2 ∧
    varianceAdj n (fun A => (entryAdj n i j A) ^ 2) = 1 / 4 ∧
    (1 / 4 : ℝ) = sigmaVal ^ 2 ∧
    expectedAdj n (fun A => (entryAdj n i j A) ^ (2 * k)) = 1 / 4 ^ k

end Audit.A3672s19
