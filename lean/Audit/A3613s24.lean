import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s24

def AdjK3 (a b : Fin 3) : Prop := a ≠ b

def AdjDoubleK3 (x y : Fin 3 × Fin 2) : Prop :=
  x.2 ≠ y.2 ∧ AdjK3 x.1 y.1

def AdjK22 (x y : Fin 2 × Fin 2) : Prop :=
  x.1 ≠ y.1

def AdjCopies {V : Type} (adj : V → V → Prop) {n : Nat} (x y : Fin n × V) : Prop :=
  x.1 = y.1 ∧ adj x.2 y.2

def IsIndependent {V : Type} (adj : V → V → Prop) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ adj a b

def claim_1 : Prop :=
  (∃ s : Finset (Fin 2 × (Fin 3 × Fin 2)),
    IsIndependent (AdjCopies AdjDoubleK3) s ∧
    (s.filter fun x => x.2.2 = 0).card = 3 ∧
    (s.filter fun x => x.2.2 = 1).card = 3) ∧
  ¬ ∃ t : Finset (Fin 3 × (Fin 2 × Fin 2)),
    IsIndependent (AdjCopies AdjK22) t ∧
    (t.filter fun x => x.2.1 = 0).card = 3 ∧
    (t.filter fun x => x.2.1 = 1).card = 3

end Audit.A3613s24
