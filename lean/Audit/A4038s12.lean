import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s12

noncomputable def larsSign (x : ℝ) : ℝ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

noncomputable def larsFit {n m : ℕ} (X : Fin n → Fin m → ℝ)
    (b : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, X i j * b j

noncomputable def larsError {n m : ℕ} (X : Fin n → Fin m → ℝ)
    (y : Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - larsFit X b i) ^ 2

noncomputable def larsNorm {m : ℕ} (b : Fin m → ℝ) : ℝ :=
  ∑ j, |b j|

noncomputable def larsCorr {n m : ℕ} (X : Fin n → Fin m → ℝ)
    (y : Fin n → ℝ) (b : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - larsFit X b i)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (t : ℝ) (b : Fin m → ℝ) (C : ℝ),
    (∑ i, y i) = 0 →
    (∀ j, (∑ i, X i j) = 0 ∧ (∑ i, (X i j) ^ 2) = 1) →
    Function.Injective (larsFit X) →
    larsNorm b ≤ t →
    (∀ a, larsNorm a ≤ t → larsError X y b ≤ larsError X y a) →
    (∀ k, |larsCorr X y b k| ≤ C) →
    (∃ k, |larsCorr X y b k| = C) →
    ∀ j, b j ≠ 0 →
      larsCorr X y b j = C * larsSign (b j) ∧
      larsSign (b j) = larsSign (larsCorr X y b j)

end Audit.A4038s12
