import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9800s1

def fig5meet : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1],
    ![0, 0, 2, 0, 2],
    ![0, 0, 0, 3, 3],
    ![0, 1, 2, 3, 4]]

def fig5join : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4],
    ![1, 1, 4, 4, 4],
    ![2, 4, 2, 4, 4],
    ![3, 4, 4, 3, 4],
    ![4, 4, 4, 4, 4]]

def fig7meet : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 1, 1],
    ![0, 0, 2, 0, 0, 2, 2],
    ![0, 0, 0, 3, 0, 3, 3],
    ![0, 1, 0, 0, 4, 1, 4],
    ![0, 1, 2, 3, 1, 5, 5],
    ![0, 1, 2, 3, 4, 5, 6]]

def fig7join : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 3, 4, 5, 6],
    ![1, 1, 5, 5, 4, 5, 6],
    ![2, 5, 2, 5, 6, 5, 6],
    ![3, 5, 5, 3, 6, 5, 6],
    ![4, 4, 6, 6, 4, 6, 6],
    ![5, 5, 5, 5, 6, 5, 6],
    ![6, 6, 6, 6, 6, 6, 6]]

def fig10meet : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 1, 0, 1, 1, 1],
    ![0, 0, 2, 0, 0, 2, 0, 2, 2, 2],
    ![0, 0, 0, 3, 0, 3, 3, 3, 3, 3],
    ![0, 1, 0, 0, 4, 1, 0, 4, 1, 4],
    ![0, 1, 2, 3, 1, 5, 3, 5, 5, 5],
    ![0, 0, 0, 3, 0, 3, 6, 3, 6, 6],
    ![0, 1, 2, 3, 4, 5, 3, 7, 5, 7],
    ![0, 1, 2, 3, 1, 5, 6, 5, 8, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

def fig10join : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 1, 5, 5, 4, 5, 8, 7, 8, 9],
    ![2, 5, 2, 5, 7, 5, 8, 7, 8, 9],
    ![3, 5, 5, 3, 7, 5, 6, 7, 8, 9],
    ![4, 4, 7, 7, 4, 7, 9, 7, 9, 9],
    ![5, 5, 5, 5, 7, 5, 8, 7, 8, 9],
    ![6, 8, 8, 6, 9, 8, 6, 9, 8, 9],
    ![7, 7, 7, 7, 7, 7, 9, 7, 9, 9],
    ![8, 8, 8, 8, 9, 8, 8, 9, 8, 9],
    ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def modularLaw {L : Type} [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

def topCopy {n : ℕ} (meet join : Fin n → Fin n → Fin n) (one : Fin n)
    (L : Type) [Lattice L] [OrderTop L] : Prop :=
  ∃ f : Fin n → L, Function.Injective f ∧ f one = ⊤ ∧
    (∀ i j, f (meet i j) = f i ⊓ f j) ∧ (∀ i j, f (join i j) = f i ⊔ f j)

def excludesThree (L : Type) [Lattice L] [OrderTop L] : Prop :=
  ¬ topCopy fig5meet fig5join 4 L ∧
  ¬ topCopy fig7meet fig7join 6 L ∧
  ¬ topCopy fig10meet fig10join 9 L

def topDistributive (L : Type) [Lattice L] [OrderTop L] : Prop :=
  ∀ c a b : L, a ⊔ b = ⊤ → c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [OrderTop L] [Finite L] [Nontrivial L],
    modularLaw (L := L) → (topDistributive L ↔ excludesThree L)

end Audit.A9800s1
