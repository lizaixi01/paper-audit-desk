import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s15

def paperKAdj (n : ℕ) (u v : Fin n) : Bool :=
  decide (u ≠ v)

def paperH1Adj (n k : ℕ) (u v : Fin n) : Bool :=
  decide (u ≠ v ∧ (u.val < k ∨ v.val < k))

def paperTAdj (n p : ℕ) (u v : Fin n) : Bool :=
  decide (u ≠ v ∧ (u.val % p) ≠ (v.val % p))

def paperCactusTwoAdj (m1 m2 : ℕ) (u v : Fin ((m1 + m2) - 1)) : Bool :=
  let first : Fin ((m1 + m2) - 1) → Bool := fun x => decide (x.val < m1)
  let second : Fin ((m1 + m2) - 1) → Bool := fun x =>
    decide (x.val = 0 ∨ (m1 ≤ x.val ∧ x.val < ((m1 + m2) - 1)))
  decide (u ≠ v) && ((first u && first v) || (second u && second v))

def paperEdgeCount (n : ℕ) (A : Fin n → Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => A p.1 p.2 = true)).card / 2

def paperEK (n : ℕ) : ℕ :=
  paperEdgeCount n (paperKAdj n)

def paperET (n p : ℕ) : ℕ :=
  paperEdgeCount n (paperTAdj n p)

def paperEH1 (n k : ℕ) : ℕ :=
  paperEdgeCount n (paperH1Adj n k)

def paperEB2 (m1 m2 : ℕ) : ℕ :=
  paperEdgeCount ((m1 + m2) - 1) (paperCactusTwoAdj m1 m2)

def claim_1 : Prop :=
  ∀ k : ℕ, 5 ≤ 2 * k + 1 →
    ((∀ a b : ℕ,
        2 * k + 1 ≤ a →
        (b = 3 * k - 1 ∨ b = 3 * k) →
        paperET a 2 + paperEH1 b k < paperET (a + b - 1) 2) ∧
      (∀ a b : ℕ,
        2 * k + 1 ≤ a →
        2 ≤ b →
        b ≤ 2 * k →
        paperET a 2 + paperEK b < paperET (a + b - 1) 2) ∧
      (∀ a b : ℕ,
        (a = 3 * k - 1 ∨ a = 3 * k) →
        (b = 3 * k - 1 ∨ b = 3 * k) →
        paperEH1 a k + paperEH1 b k < paperET (a + b - 1) 2) ∧
      (∀ a b : ℕ,
        (a = 3 * k - 1 ∨ a = 3 * k) →
        k ≤ b →
        b ≤ 2 * k →
        paperEH1 a k + paperEK b < paperET (a + b - 1) 2) ∧
      (∀ a b : ℕ,
        (a = 3 * k - 1 ∨ a = 3 * k) →
        2 ≤ b →
        b ≤ k →
        paperEH1 a k + paperEK b < paperEB2 (2 * k) (a + b - 2 * k)))

end Audit.A3006s15
