import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s17

def GkAdj (k : ℕ) (a b : Fin (5 * k)) : Prop :=
  let av := a.val
  let bv := b.val
  (∃ i ∈ Finset.range k,
    let base := 5 * i
    (av = base ∧ bv = base + 1) ∨
    (av = base + 1 ∧ bv = base + 3) ∨
    (av = base + 3 ∧ bv = base + 4) ∨
    (av = base + 4 ∧ bv = base + 2) ∨
    (av = base + 2 ∧ bv = base) ∨
    (bv = base ∧ av = base + 1) ∨
    (bv = base + 1 ∧ av = base + 3) ∨
    (bv = base + 3 ∧ av = base + 4) ∨
    (bv = base + 4 ∧ av = base + 2) ∨
    (bv = base + 2 ∧ av = base))
  ∨
  (∃ j ∈ Finset.Icc 1 (k - 1),
    (av = 5 * j - 1 ∧ bv = 5 * j) ∨
    (bv = 5 * j - 1 ∧ av = 5 * j))

def PrismAdj (k : ℕ) (a b : Fin (5 * k) × Fin 2) : Prop :=
  (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ GkAdj k a.1 b.1) ∨
  (a.1 = b.1 ∧ a.2 ≠ b.2)

def IsTDSet (k : ℕ) (S : Finset (Fin (5 * k) × Fin 2)) : Prop :=
  ∀ v : Fin (5 * k) × Fin 2, ∃ u ∈ S, PrismAdj k v u

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ S : Finset (Fin (5 * k) × Fin 2), IsTDSet k S → 3 * k ≤ S.card) ∧
    (∃ S : Finset (Fin (5 * k) × Fin 2), IsTDSet k S ∧ S.card = 3 * k)

end Audit.A3461s17
