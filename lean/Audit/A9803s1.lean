import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9803s1

def diagrams : List (ℕ × List (ℕ × ℕ)) :=
  [(11, [(0,9), (0,10), (2,7), (3,6), (4,5), (5,1), (6,1), (7,5), (7,6), (8,2), (9,3), (9,8), (10,4), (10,8)]),
  (8, [(0,2), (0,3), (0,4), (2,7), (3,6), (4,5), (5,1), (6,1), (7,5), (7,6)]),
  (9, [(0,4), (0,8), (2,7), (3,6), (4,5), (5,1), (6,1), (7,5), (7,6), (8,2), (8,3)]),
  (8, [(0,6), (0,7), (2,1), (3,1), (4,1), (5,2), (6,3), (6,5), (7,4), (7,5)]),
  (9, [(0,7), (0,8), (2,5), (3,5), (4,1), (5,1), (6,2), (7,3), (7,6), (8,4), (8,6)]),
  (7, [(0,4), (0,6), (2,5), (3,1), (4,5), (5,1), (6,2), (6,3)])]

def appears {L : Type} [Lattice L] (a : L) (n : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  ∃ f : ℕ → L, f 2 = a ∧
    (∀ i < n, ∀ j < n, f i = f j → i = j) ∧
    (∀ i < n, ∀ j < n, f i ≤ f j ↔
      Relation.ReflTransGen (fun x y : ℕ => (x,y) ∈ edges) i j) ∧
    (∀ i < n, ∀ j < n, (∃ k < n, f k = (f i ⊓ f j)) ∧ (∃ k < n, f k = (f i ⊔ f j)))

def nullLaw {L : Type} [Lattice L] [BoundedOrder L] (a : L) (V : L → L → L) : Prop :=
  a ≠ ⊥ ∧ a ≠ ⊤ ∧
  (∀ x y, V x y = V y x) ∧
  (∀ x y z, V x (V y z) = V (V x y) z) ∧
  (∀ x y z, x ≤ y → V x z ≤ V y z ∧ V z x ≤ V z y) ∧
  (∀ x, x ≤ a → V x ⊥ = x) ∧
  (∀ x, a ≤ x → V x ⊤ = x) ∧
  (∀ x, V x x = x)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (a : L),
    ∀ d ∈ diagrams, appears a d.1 d.2 → ¬ ∃ V : L → L → L, nullLaw a V

end Audit.A9803s1
