import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s12

abbrev Ranking (n : ℕ) := Equiv.Perm (Fin n)

/-- Larger ranks are preferred. Count ordered pairs supported by both orders. -/
def agreement {n m : ℕ} (P : Fin m → Ranking n) (r : Ranking n) : ℕ :=
  ∑ a, ∑ i, ∑ j, if r i < r j ∧ P a i < P a j then 1 else 0

def strictResults {n m : ℕ} (P : Fin m → Ranking n) (k b : Ranking n) : Prop :=
  (∀ r : Ranking n, r ≠ k → agreement P r < agreement P k) ∧
  (∀ i j, b i < b j ↔ (∑ a, (P a i).val) < ∑ a, (P a j).val)

def extremes {n : ℕ} (k b : Ranking n) : Prop :=
  ∀ i j, (∀ x, k x ≤ k i) → (∀ x, k j ≤ k x) → b j < b i

/-- Theorem 7.2, total orders with strict results. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k b : Ranking n,
    (∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → Ranking n, strictResults P k b) ↔
      extremes k b ∧ extremes b k

end Audit.A5082s12
