import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1892s4

def kPath (n k : ℕ) (i j : Fin n) : Prop :=
  i.val ≠ j.val ∧ Nat.dist i.val j.val ≤ k

noncomputable def kPathDegree (n k : ℕ) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => kPath n k w v)).card

noncomputable def prod_1c_kPath (n k : ℕ) (c : ℝ) : ℝ := by
  classical
  exact Finset.univ.prod (fun v => ((kPathDegree n k v : ℕ) : ℝ) ^ c)

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < k → k + 1 ≤ n → n ≤ 2 * k →
    prod_1c_kPath n k 1 =
      ((n - 1 : ℕ) : ℝ) ^ (1 : ℝ) *
        Finset.prod (Finset.Icc k (n - 2)) (fun i => ((i : ℕ) : ℝ) ^ (2 : ℝ))

end Audit.A1892s4
