import Mathlib

set_option autoImplicit false

namespace Audit.A1892s4

abbrev kPathAdj (n k : ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ Nat.dist a.val b.val ≤ k

def kPathDegree (n k : ℕ) (a : Fin n) : ℕ :=
  (Finset.univ.filter (fun b => a ≠ b ∧ Nat.dist a.val b.val ≤ k)).card

noncomputable def firstGenMultZagrebKPath (n k : ℕ) (c : ℝ) : ℝ :=
  ∏ v : Fin n, ((kPathDegree n k v : ℝ) ^ c)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ c : ℝ, 0 < n → 0 < k → 0 < c → c = 1 → k + 1 ≤ n → n ≤ 2 * k →
    firstGenMultZagrebKPath n k c =
      ((n : ℝ) - 1) ^ c * ∏ i ∈ Finset.Icc k (n - 2), (i : ℝ) ^ (2 * c)

end Audit.A1892s4
