import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1968

def exactValuation (b n k : Nat) : Prop :=
  b^k ∣ n ∧ ¬ b^(k+1) ∣ n

def exactOrder (q m t : Nat) : Prop :=
  0 < t ∧ q^t % m = 1 ∧ ∀ e : Nat, 0 < e → e < t → q^e % m ≠ 1

def claim_1 : Prop :=
  ∀ q p k k₀ : Nat, Nat.Prime q → q%2 = 1 → Nat.Prime p → p%2 = 1 →
    p ∣ q^2-1 → exactValuation 2 (q-1) k₀ → k₀ < k →
    exactOrder q (2^k) (2^(k-k₀))

def claim_2 : Prop :=
  ∀ q t a b c : Nat, q%2 = 1 → 1 < q → 0 < t →
    exactValuation 2 (q^t-1) a → exactValuation 2 (q-1) b →
    exactValuation 2 t c → a ≤ b+c-1

def claim_3 : Prop :=
  ∀ q p k k₁ k₂ t : Nat, Nat.Prime q → q%2 = 1 → Nat.Prime p → p%2 = 1 →
    p ∣ q+1 → exactValuation p (q-1) k₁ → exactValuation p (q+1) k₂ →
    k₁ < k → exactOrder q (p^k) t →
    (t:ℚ) = 2*(p:ℚ)^((k:Int)-(k₂:Int))

end Audit.A1968
