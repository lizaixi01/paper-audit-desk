import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s85

variable {F : Type*} [Field F] [Fintype F]

noncomputable def reedSolomonDistance (D : Finset F) (k : ℕ) (u : Polynomial F) : ℕ := by
  classical
  exact sInf {r : ℕ | ∃ v : Polynomial F,
    v.natDegree ≤ k - 1 ∧
      r = (D.filter (fun x => u.eval x ≠ v.eval x)).card}

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (D : Finset F) (u : Polynomial F),
    Fintype.card F = q →
    D.card = n →
    0 < n →
    1 ≤ k → k ≤ n →
    q ≥ n → n ≥ q - 1 → q > 5 →
    u.natDegree = k + 1 →
    k + 1 ≤ n - 1 →
    2 < k → k < q - 3 →
    reedSolomonDistance D k u ≠ n - k

end Audit.A3348s85
