import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Bounds.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4061s52

noncomputable def hybridDot {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * w i

noncomputable def hybridFit {n m : ℕ} (X : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, b j * X j i

noncomputable def hybridR2 {n : ℕ} (y fit : Fin n → ℝ) : ℝ :=
  1 - hybridDot (y - fit) (y - fit) / hybridDot y y

noncomputable def hybridStep {n m : ℕ} (X : Fin m → Fin n → ℝ) (y prev nextFit : Fin n → ℝ)
    (active : Finset (Fin m)) (gammaHat gammaBar : ℝ) : Prop :=
  let c := fun j => hybridDot (X j) (y - prev)
  ∃ (C A : ℝ) (w : Fin m → ℝ),
    let u := hybridFit X w
    let a := fun j => hybridDot (X j) u
    let candidates : Set ℝ := {t | 0 < t ∧ ∃ j ∉ active,
      t = (C - c j) / (A - a j) ∨ t = (C + c j) / (A + a j)}
    0 < C ∧ 0 < A ∧ active.Nonempty ∧
    (∀ j, |c j| ≤ C ∧ (j ∈ active ↔ |c j| = C)) ∧
    (∀ j ∉ active, w j = 0) ∧ hybridDot u u = 1 ∧
    (∀ j ∈ active, c j * a j = C * A) ∧
    gammaBar = C / A ∧
    (if active = Finset.univ then gammaHat = gammaBar else IsLeast candidates gammaHat) ∧
    (∀ i, nextFit i = prev i + gammaHat * u i)

def claim_1 : Prop :=
  ∀ (n m k : ℕ) (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (mu : ℕ → Fin n → ℝ) (active : ℕ → Finset (Fin m))
    (gammaHat gammaBar : ℕ → ℝ) (bOLS : Fin m → ℝ),
    1 ≤ k → k ≤ m →
    (∑ i, y i) = 0 → 0 < hybridDot y y →
    (∀ j, (∑ i, X j i) = 0 ∧ hybridDot (X j) (X j) = 1) →
    Function.Injective (hybridFit X) →
    mu 0 = 0 →
    (∀ r, 1 ≤ r → r ≤ k →
      hybridStep X y (mu (r - 1)) (mu r) (active r) (gammaHat r) (gammaBar r)) →
    (∀ j ∉ active k, bOLS j = 0) →
    (∀ j ∈ active k, hybridDot (X j) (y - hybridFit X bOLS) = 0) →
    let rho := gammaHat k / gammaBar k
    hybridR2 y (hybridFit X bOLS) - hybridR2 y (mu k) =
      (1 - rho ^ 2) / (rho * (2 - rho)) *
        (hybridR2 y (mu k) - hybridR2 y (mu (k - 1)))

end Audit.A4061s52
