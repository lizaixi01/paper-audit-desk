import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace Audit.A1734

def replaceVertex {n : Nat} (u v w : Fin n) : Fin n := if w = u then v else w

def duplicateAdj {n : Nat} (adj : Fin n → Fin n → Prop) (u v : Fin n)
    (a b : Fin n) : Prop :=
  adj (replaceVertex u v a) (replaceVertex u v b)

def hasClique {n : Nat} (adj : Fin n → Fin n → Prop) (k : Nat) : Prop :=
  ∃ vertices : Fin k → Fin n, Function.Injective vertices ∧
    ∀ a b, a ≠ b → adj (vertices a) (vertices b)

def claim_1 : Prop :=
  ∀ (n r : Nat) (adj : Fin n → Fin n → Prop) (u v : Fin n),
    (∀ a, ¬ adj a a) → (∀ a b, adj a b → adj b a) → u ≠ v → ¬ adj u v →
    ¬ hasClique adj (r + 1) → ¬ hasClique (duplicateAdj adj u v) (r + 1)

end Audit.A1734
