import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s105

-- Sections 2 and 3, using the binary symplectic coordinates of Eq. (2).
abbrev PauliWord (n : ℕ) := Fin n → ZMod 2 × ZMod 2

def wt {n : ℕ} (x : PauliWord n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ (0, 0)).card

def orthogonalTo {n : ℕ} (C : Finset (PauliWord n)) (x : PauliWord n) : Prop :=
  ∀ y ∈ C, (∑ i : Fin n, ((x i).1 * (y i).2 + (x i).2 * (y i).1)) = 0

-- Theorem 1 uses a distance lower bound. At k = 0 test all nonzero
-- words of the self-dual code, as required by the pure-state convention.
def hasParameters (n k d : ℕ) : Prop :=
  ∃ C : Finset (PauliWord n), C.card = 2^(n-k) ∧
    (0 : PauliWord n) ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
    (∀ x ∈ C, orthogonalTo C x) ∧
    (∀ x, orthogonalTo C x → x ∉ C → d ≤ wt x) ∧
    (k = 0 → (∀ x, orthogonalTo C x ↔ x ∈ C) ∧
      (∀ x ∈ C, x ≠ 0 → d ≤ wt x) ∧ (∃ x ∈ C, x ≠ 0 ∧ wt x = d))

-- Section 7, example (iii), including the printed [[19,3,3]].
def claim_1 : Prop :=
  ¬ hasParameters 7 0 4 ∧ ¬ hasParameters 15 4 5 ∧
  ¬ hasParameters 15 7 4 ∧ ¬ hasParameters 16 8 4 ∧
  ¬ hasParameters 19 3 3 ∧ ¬ hasParameters 22 14 4 ∧ ¬ hasParameters 25 0 10

end Audit.A4037s105
