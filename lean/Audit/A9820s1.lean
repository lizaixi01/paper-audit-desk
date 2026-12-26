import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9820s1

open Finset
variable {n : ℕ}

def below (m : Fin n → Fin n → Fin n) (x y : Fin n) := m x y = x

def orderData (m j : Fin n → Fin n → Fin n) (e : Finset (Fin n × Fin n)) : Prop :=
  let R := below m
  (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧
  (∀ x y z, R x y → R y z → R x z) ∧
  (∀ x y z, (R z (m x y) ↔ R z x ∧ R z y) ∧
              (R (j x y) z ↔ R x z ∧ R y z)) ∧
  (∀ x y, (x,y) ∈ e ↔ R x y ∧ x ≠ y ∧
    ∀ z, R x z → R z y → z = x ∨ z = y)

def modular (m j : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z, below m x z → j x (m y z) = m (j x y) z

def bothIrr (m j : Fin n → Fin n → Fin n) (x : Fin n) : Prop :=
  (∀ u v, x = j u v → x = u ∨ x = v) ∧ (∀ u v, x = m u v → x = u ∨ x = v)

def linearPt (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

def drawing (e : Finset (Fin n × Fin n)) (P : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective P ∧
  (∀ a b, (a,b) ∈ e → (P a).2 < (P b).2) ∧
  (∀ a b, (a,b) ∈ e → ∀ x t, 0 < t → t < 1 → linearPt (P a) (P b) t ≠ P x) ∧
  (∀ a b c d, (a,b) ∈ e → (c,d) ∈ e → (a,b) ≠ (c,d) →
    ∀ s t, 0 < s → s < 1 → 0 < t → t < 1 →
      linearPt (P a) (P b) s ≠ linearPt (P c) (P d) t)

def meetF : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 2, 0, 0, 2, 0, 2, 2, 2],
    ![0, 0, 0, 3, 0, 3, 0, 3, 3, 3],
    ![0, 0, 0, 0, 4, 4, 0, 4, 4, 4],
    ![0, 1, 2, 3, 4, 5, 1, 5, 5, 5],
    ![0, 1, 0, 0, 0, 1, 6, 6, 1, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7, 5, 7],
    ![0, 1, 2, 3, 4, 5, 1, 5, 8, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

def joinF : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 1, 5, 5, 5, 5, 6, 7, 8, 9],
    ![2, 5, 2, 5, 5, 5, 7, 7, 8, 9],
    ![3, 5, 5, 3, 5, 5, 7, 7, 8, 9],
    ![4, 5, 5, 5, 4, 5, 7, 7, 8, 9],
    ![5, 5, 5, 5, 5, 5, 7, 7, 8, 9],
    ![6, 6, 7, 7, 7, 7, 6, 7, 9, 9],
    ![7, 7, 7, 7, 7, 7, 7, 7, 9, 9],
    ![8, 8, 8, 8, 8, 8, 9, 9, 8, 9],
    ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def edgesF : Finset (Fin 10 × Fin 10) :=
  {(0,1), (0,2), (0,3), (0,4), (1,5), (2,5), (3,5), (4,5), (1,6), (5,7), (5,8), (6,7), (7,9), (8,9)}

def picture : Fin 10 → ℝ × ℝ :=
  ![(0,0),(-3,1),(-1,1),(1,1),(3,1),(0,2),(-6,2),(-3,3),(3,3),(0,4)]

def sideOne (B : Finset (Fin 10)) : Prop :=
  ∃! z, z ∈ B ∧ bothIrr meetF joinF z

def claim_1 : Prop :=
  orderData meetF joinF edgesF ∧ drawing edgesF picture ∧ modular meetF joinF ∧
  (∀ x, meetF x 0 = 0 ∧ joinF x 9 = 9) ∧
  ¬ (bothIrr meetF joinF 0 ∧ bothIrr meetF joinF 9) ∧
  (sideOne {0,1,6,7,9} ∨ sideOne {0,4,5,8,9}) ∧
  ∀ a b c : Fin 10, joinF a b = 9 →
    meetF c (joinF a b) = joinF (meetF c a) (meetF c b)

end Audit.A9820s1
