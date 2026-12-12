import Mathlib

set_option autoImplicit false

namespace Audit.A2546s10

def crossSet {m : ℕ} (A B : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun p => p.card = 2 ∧ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))

def famK (m k : ℕ) : Finset (Finset (Finset (Fin m))) :=
  (Finset.univ.filter fun A : Finset (Fin m) => A.card = 2 * k).image
    fun A => crossSet A (Finset.univ \ A)

noncomputable def incVec {m : ℕ} (S : Finset (Finset (Fin m))) (p : Finset (Fin m)) : ℝ :=
  if p ∈ S then (1 : ℝ) else 0

noncomputable def distInc {m : ℕ} (X Y : Finset (Finset (Fin m))) : ℝ :=
  Real.sqrt (∑ p, (incVec X p - incVec Y p) ^ 2)

def realizesMinDist (m k : ℕ) (X Y : Finset (Finset (Fin m))) : Prop :=
  X ∈ famK m k ∧ Y ∈ famK m k ∧ X ≠ Y ∧
    ∀ X' ∈ famK m k, ∀ Y' ∈ famK m k, X' ≠ Y' →
      distInc X Y ≤ distInc X' Y'

def claim_1 : Prop :=
  ∀ (m k : ℕ), m = 4 * k →
    (∃ p : ℕ, Nat.Prime p ∧ ∃ e : ℕ, e ≠ 0 ∧ p ^ e = k) →
    ∀ F : Finset (Finset (Finset (Fin m))), F ⊆ famK m k →
      2 * Nat.choose (m - 1) (m / 4 - 1) < F.card →
      ∃ X ∈ F, ∃ Y ∈ F, X ≠ Y ∧ realizesMinDist m k X Y

end Audit.A2546s10
