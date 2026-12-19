import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s22

-- Figure 3, in column order 0 a b c d h g e f 1.
def heightL : Fin 10 → ℕ := ![0,1,2,3,3,3,4,5,5,6]

def belowL (x y : Fin 10) : Prop := x = y ∨ heightL x < heightL y

def joinOf (S : Finset (Fin 10)) (j : Fin 10) : Prop :=
  (∀ s ∈ S, belowL s j) ∧ ∀ u, (∀ s ∈ S, belowL s u) → belowL j u

def op : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 2, 2, 2, 2, 2, 2, 2],
    ![0, 1, 2, 2, 2, 2, 2, 3, 3, 3],
    ![0, 1, 2, 2, 2, 2, 2, 4, 4, 4],
    ![0, 1, 2, 2, 2, 2, 2, 5, 5, 5],
    ![0, 1, 2, 2, 2, 2, 2, 6, 6, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7, 6, 7],
    ![0, 1, 2, 3, 4, 5, 6, 6, 8, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

def claim_1 : Prop :=
  (∀ x, op 9 x = x) ∧
  (∀ x y z, belowL y z → belowL (op x y) (op x z)) ∧
  (∀ x y, op x y = op y x) ∧
  (∀ x y z, op (op x y) z = op x (op y z)) ∧
  (∀ (x : Fin 10) (S : Finset (Fin 10)), S.Nonempty →
    ∀ j, joinOf S j → joinOf (S.image (op x)) (op x j))

end Audit.A4765s22
