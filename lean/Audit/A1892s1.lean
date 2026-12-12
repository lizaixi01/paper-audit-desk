import Mathlib

set_option autoImplicit false

namespace Audit.A1892s1

def IsKStar (n k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y : Fin n, G.Adj x y ↔ ((x.val < k ∧ y.val < k ∧ x ≠ y) ∨ (x.val < k ∧ k ≤ y.val) ∨ (k ≤ x.val ∧ y.val < k))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Preconnected)
    (hstar : IsKStar n k G),
    (∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k),
      G.degree ⟨i - 1, by omega⟩ = n - k) ∧
    (∀ (i : ℕ) (hik1 : k + 1 ≤ i) (hin : i ≤ n),
      G.degree ⟨i - 1, by omega⟩ = k)

end Audit.A1892s1
