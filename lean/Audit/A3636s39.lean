import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s39

open scoped BigOperators

def signedAdj {V : Type} (A : Matrix V V ℝ) : Prop :=
  (∀ v, A v v = 0) ∧ (∀ v w, A v w = A w v) ∧
  ∀ v w, A v w = 0 ∨ A v w = 1 ∨ A v w = -1
def cycle {V : Type} (A : Matrix V V ℝ) (n : ℕ) (v : ℕ → V) : Prop :=
  3 ≤ n ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
  ∀ j < n, A (v j) (v (j+1)) ≠ 0
def claim_1 : Prop :=
  ∀ (V : Type) (A : Matrix V V ℝ), signedAdj A →
  ∀ n v, cycle A n v →
    ((∏ j ∈ Finset.range n, A (v j) (v (j+1))) = 1 ↔
      ((Finset.range n).filter fun j => A (v j) (v (j+1)) = -1).card % 2 = 0)

end Audit.A3636s39
