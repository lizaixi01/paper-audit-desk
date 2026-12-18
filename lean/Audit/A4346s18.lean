import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s18

open scoped Classical

/-- A function f : {0, 1}^n -> {-1, 1} takes values in {-1, 1}. -/
def isBooleanFn {n : ℕ} (f : (Fin n → Bool) → ℤ) : Prop :=
  ∀ x : Fin n → Bool, f x = -1 ∨ f x = 1

/-- A boolean function f : {0, 1}^n -> {-1, 1} is simply-rooted if the family
F = f^{-1}(-1) is simply-rooted: for every x with f x = -1, there is i with x i = true
such that every y with y i = true and supp(y) ⊆ supp(x) satisfies f y = -1. -/
def isSimplyRootedFn {n : ℕ} (f : (Fin n → Bool) → ℤ) : Prop :=
  ∀ x : Fin n → Bool, f x = -1 →
    ∃ i : Fin n, x i = true ∧
      ∀ y : Fin n → Bool, y i = true → (∀ j : Fin n, y j = true → x j = true) → f y = -1

/-- The i-th positive influence I_i^+(f): the fraction of pairs (x, x ⊕ e_i) with x_i = 0
such that f(x) = 1 and f(x ⊕ e_i) = -1. -/
noncomputable def posInfluenceAt {n : ℕ} (f : (Fin n → Bool) → ℤ) (i : Fin n) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n → Bool =>
    x i = false ∧ f x = 1 ∧ f (Function.update x i true) = -1)).card : ℝ) /
    (2 : ℝ) ^ ((n : ℤ) - 1)

/-- Total positive influence I^+(f) = ∑_{i=1}^n I_i^+(f). -/
noncomputable def posInfluence {n : ℕ} (f : (Fin n → Bool) → ℤ) : ℝ :=
  ∑ i : Fin n, posInfluenceAt f i

/-- Opening positive-influence bound of arXiv:1708.01434v1 (Conclusion, p. 11):
For any simply-rooted boolean function f : {0, 1}^n -> {-1, 1}, I^+(f) ≤ 1. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℤ),
    isBooleanFn f → isSimplyRootedFn f → posInfluence f ≤ 1

end Audit.A4346s18
