import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s24

abbrev Point := Fin 10

def level : Point → ℕ := ![0, 1, 2, 3, 3, 3, 4, 5, 5, 6]

def below (x y : Point) : Prop := x = y ∨ level x < level y

def tableNine : Point → Point → Point :=
  ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,1,1,1,1,1,1],
    ![0,1,2,2,2,2,2,2,2,2],
    ![0,1,2,2,2,2,2,3,3,3],
    ![0,1,2,2,2,2,2,4,4,4],
    ![0,1,2,2,2,2,2,5,5,5],
    ![0,1,2,2,2,2,2,6,6,6],
    ![0,1,2,3,4,5,6,7,6,7],
    ![0,1,2,3,4,5,6,6,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]

def leastUpper (S : Set Point) (u : Point) : Prop :=
  (∀ s ∈ S, below s u) ∧ ∀ v, (∀ s ∈ S, below s v) → below u v

def claim_1 : Prop :=
  (∀ x y, tableNine x y = tableNine y x) ∧
  (∀ x y z, tableNine (tableNine x y) z = tableNine x (tableNine y z)) ∧
  (∀ x, tableNine x 9 = x ∧ tableNine 9 x = x) ∧
  (∀ x y z, below x y → below (tableNine x z) (tableNine y z)) ∧
  (∀ x y, below (tableNine x y) x ∧ below (tableNine x y) y) ∧
  (∀ x S u, S.Nonempty → leastUpper S u →
    leastUpper ((tableNine x) '' S) (tableNine x u))

end Audit.A4765s24
