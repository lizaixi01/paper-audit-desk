import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s10

open Finset
open scoped Classical

variable {m n k : ℕ}

abbrev Profits (n k : ℕ) := Fin n → Fin k → ℝ
abbrev Columns (m n k : ℕ) := Fin m → Fin n → Fin k → ℝ
abbrev Prices (m : ℕ) := Fin m → ℝ

noncomputable def net (f : Profits n k) (g : Columns m n k) (p : Prices m)
    (t : Fin n) (j : Fin k) :=
  f t j - ∑ i, p i * g i t j

def bestAction (z : Fin k → ℝ) : Option (Fin k) → Prop
  | none => ∀ j, z j ≤ 0
  | some j => 0 < z j ∧ ∀ q, z q ≤ z j

def claim_1 : Prop :=
  ∀ m n k : ℕ, 0 < m → 0 < n → 0 < k →
  ∀ (f : Profits n k) (g : Columns m n k),
    (∀ t j, 0 ≤ f t j) → (∀ i t j, 0 ≤ g i t j ∧ g i t j ≤ 1) →
  ∀ choice : {p : Prices m // ∀ i, 0 ≤ p i} → Fin n → Option (Fin k),
    (∀ p t, bestAction (net f g p.val t) (choice p t)) →
    (Set.range choice).ncard ≤ n^m * k^(2*m)

end Audit.A4427s10
