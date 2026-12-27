import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9800s3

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

def diagramClaim {n : ℕ} (m j : Fin n → Fin n → Fin n) (one : Fin n) : Prop :=
  (∀ x y, m x y = m y x ∧ j x y = j y x) ∧
  (∀ x, m x x = x ∧ j x x = x ∧ j x one = one) ∧
  (∀ x y z, m (m x y) z = m x (m y z) ∧ j (j x y) z = j x (j y z)) ∧
  (∀ x y, m x (j x y) = x ∧ j x (m x y) = x) ∧
  (∀ a b c, m b a = b → m a (j b c) = j b (m a c)) ∧
  (∃ a b c, j a b = one ∧ m c (j a b) ≠ j (m c a) (m c b))

def claim_1 : Prop :=
  diagramClaim fig5meet fig5join 4 ∧
  diagramClaim fig7meet fig7join 6 ∧
  diagramClaim fig10meet fig10join 9

end Audit.A9800s3
