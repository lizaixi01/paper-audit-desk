import Mathlib.Data.Fin.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s7

/-- Gerencsér–Gyárfás upper bound in Section 3. A two-colouring of K_n
restricts to every n-vertex subgraph. Length k denotes k edges on k+1
vertices. The integral upper bound is floor (2n/3). -/
def claim_1 : Prop :=
  ∀ n : ℕ, ∃ col : Fin n → Fin n → Bool,
    (∀ x y : Fin n, col x y = col y x) ∧
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n) (b : Bool), Function.Injective f →
      (∀ i : Fin k, col (f i.castSucc) (f i.succ) = b) →
      3 * k ≤ 2 * n

end Audit.A4784s7
