import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4061s10

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (βhat d : Fin m → ℝ) (γ : ℝ),
    (∑ i, y i) = 0 →
    (∀ j, (∑ i, X i j) = 0 ∧ (∑ i, (X i j) ^ 2) = 1) →
    (∀ a : Fin m → ℝ, (∀ i, (∑ j, X i j * a j) = 0) → ∀ j, a j = 0) →
    let fit := fun (b : Fin m → ℝ) (i : Fin n) => ∑ j, X i j * b j
    let μhat := fit βhat
    let chat := fun (j : Fin m) => ∑ i, X i j * (y i - μhat i)
    let β := fun (t : ℝ) (j : Fin m) => βhat j + t * d j
    let S := fun (t : ℝ) => ∑ i, (y i - fit (β t) i) ^ 2
    S γ - S 0 = -2 * (∑ j, chat j * d j) * γ +
      (∑ j, d j * (∑ i, X i j * fit d i)) * γ ^ 2

end Audit.A4061s10
