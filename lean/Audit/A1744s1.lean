import Mathlib

set_option autoImplicit false

namespace Audit.A1744s1

def headConst (k : Nat) (a b : Fin 3) : Fin k → Fin 3 :=
  fun t => if t.val = 0 then a else b

def sierTail {k : Nat} (x : Fin (k + 1) → Fin 3) : Fin k → Fin 3 :=
  fun t => x (Fin.succ t)

def sierRel : (k : Nat) → (Fin k → Fin 3) → (Fin k → Fin 3) → Prop
  | 0, _, _ => False
  | k + 1, x, y =>
      (x 0 = y 0 ∧ sierRel k (sierTail x) (sierTail y)) ∨
      ∃ i j : Fin 3, i ≠ j ∧ x = headConst (k + 1) i j ∧ y = headConst (k + 1) j i

def sierGraph (k : Nat) : SimpleGraph (Fin k → Fin 3) :=
  SimpleGraph.fromRel (sierRel k)

def claim_1 : Prop :=
  ∀ (k : Nat) (hk : 1 ≤ k) (i j : Fin 3), i ≠ j →
    ∀ u v : Fin k → Fin 3, u ⟨0, by omega⟩ = j → v ⟨0, by omega⟩ = i →
      ∀ p : (sierGraph k).Walk u v, p.length = (sierGraph k).dist u v →
        headConst k i j ∈ p.support ∧ headConst k j i ∈ p.support

end Audit.A1744s1
