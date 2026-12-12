import Mathlib

set_option autoImplicit false

namespace Audit.A1892s5

abbrev AdjKPath (n k : ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ a.val ≤ b.val + k ∧ b.val ≤ a.val + k

def DegKPath (n k : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => AdjKPath n k v w)).card

def Prod2KPath (n k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n => p.1.val < p.2.val ∧ AdjKPath n k p.1 p.2),
    DegKPath n k p.1 * DegKPath n k p.2

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n → k + 1 ≤ n → n ≤ 2 * k →
    Prod2KPath n k = (n - 1) ^ (n - 1) * ∏ i ∈ Finset.Icc k (n - 2), i ^ (2 * i)

end Audit.A1892s5
