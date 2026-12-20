import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s74

variable {n m : ℕ}

noncomputable def larsFit (X : Fin n → Fin m → ℝ) (b : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, X i j * b j

noncomputable def larsS (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - larsFit X b i) ^ 2

noncomputable def larsT (b : Fin m → ℝ) : ℝ := ∑ j, |b j|

noncomputable def larsOptimal (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (b : Fin m → ℝ) (t : ℝ) : Prop :=
  larsT b = t ∧ ∀ z : Fin m → ℝ, larsT z ≤ t → larsS X y b ≤ larsS X y z

def claim_1 : Prop :=
  ∀ (N M : ℕ) (X : Fin N → Fin M → ℝ) (y : Fin N → ℝ)
    (b : Fin M → ℝ) (A : Finset (Fin M)) (C a : ℝ) (w d : Fin M → ℝ),
  (∑ i, y i) = 0 →
  (∀ j, (∑ i, X i j) = 0 ∧ (∑ i, X i j ^ 2) = 1) →
  (∀ z : Fin M → ℝ, (∀ i, larsFit X z i = 0) → ∀ j, z j = 0) →
  larsOptimal X y b (larsT b) →
  (∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, larsT b < t → t < larsT b + h →
    ∃ z : Fin M → ℝ, larsOptimal X y z t ∧ ∀ j, (j ∈ A ↔ z j ≠ 0)) →
  let c := fun j : Fin M => ∑ i, X i j * (y i - larsFit X b i)
  let s := fun j : Fin M => if c j < 0 then (-1 : ℝ) else 1
  0 < C → (∀ j, |c j| ≤ C) → (∃ j, |c j| = C) →
  (∀ j ∈ A, b j ≠ 0 ∨ (b j = 0 ∧ |c j| = C)) →
  -- The signed Gram equations G w = a 1 and a 1ᵀ w = 1 determine a and w.
  0 < a → a * (∑ j ∈ A, w j) = 1 →
  (∀ j ∈ A, (∑ k ∈ A, (∑ i, (s j * X i j) * (s k * X i k)) * w k) = a) →
  -- As in (5.46), the direction vanishes on A₂, the complement of A₁₀.
  (∀ j, b j = 0 → |c j| ≠ C → d j = 0) →
  ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, 0 ≤ γ → γ < ε →
    let z := fun j => b j + γ * d j
    let ΔS := larsS X y z - larsS X y b
    let ΔT := larsT z - larsT b
    let bound := -2 * C * ΔT + a ^ 2 * ΔT ^ 2
    bound ≤ ΔS ∧ ((∀ j ∈ A, d j = s j * w j) → (∀ j, j ∉ A → d j = 0) → ΔS = bound)

end Audit.A4038s74
