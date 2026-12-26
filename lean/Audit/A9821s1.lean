import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9821s1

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

def meetS : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 2, 0, 2, 2, 2, 2, 2, 2],
    ![0, 1, 0, 3, 1, 3, 1, 3, 3, 3],
    ![0, 1, 2, 1, 4, 4, 4, 4, 4, 4],
    ![0, 1, 2, 3, 4, 5, 4, 5, 5, 5],
    ![0, 1, 2, 1, 4, 4, 6, 4, 6, 6],
    ![0, 1, 2, 3, 4, 5, 4, 7, 5, 7],
    ![0, 1, 2, 3, 4, 5, 6, 5, 8, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

def joinS : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 1, 4, 3, 4, 5, 6, 7, 8, 9],
    ![2, 4, 2, 5, 4, 5, 6, 7, 8, 9],
    ![3, 3, 5, 3, 5, 5, 8, 7, 8, 9],
    ![4, 4, 4, 5, 4, 5, 6, 7, 8, 9],
    ![5, 5, 5, 5, 5, 5, 8, 7, 8, 9],
    ![6, 6, 6, 8, 6, 8, 6, 9, 8, 9],
    ![7, 7, 7, 7, 7, 7, 9, 7, 9, 9],
    ![8, 8, 8, 8, 8, 8, 8, 9, 8, 9],
    ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def meetP : Fin 13 → Fin 13 → Fin 13 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1],
    ![0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2],
    ![0, 1, 0, 3, 1, 3, 1, 3, 3, 3, 0, 0, 3],
    ![0, 1, 2, 1, 4, 4, 4, 4, 4, 4, 10, 11, 4],
    ![0, 1, 2, 3, 4, 5, 4, 5, 5, 5, 10, 11, 5],
    ![0, 1, 2, 1, 4, 4, 6, 4, 6, 6, 10, 11, 4],
    ![0, 1, 2, 3, 4, 5, 4, 7, 5, 7, 10, 11, 5],
    ![0, 1, 2, 3, 4, 5, 6, 5, 8, 8, 10, 11, 5],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![0, 0, 0, 0, 10, 10, 10, 10, 10, 10, 10, 0, 10],
    ![0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 0, 11, 11],
    ![0, 1, 2, 3, 4, 5, 4, 5, 5, 12, 10, 11, 12]]

def joinP : Fin 13 → Fin 13 → Fin 13 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    ![1, 1, 4, 3, 4, 5, 6, 7, 8, 9, 4, 4, 12],
    ![2, 4, 2, 5, 4, 5, 6, 7, 8, 9, 4, 4, 12],
    ![3, 3, 5, 3, 5, 5, 8, 7, 8, 9, 5, 5, 12],
    ![4, 4, 4, 5, 4, 5, 6, 7, 8, 9, 4, 4, 12],
    ![5, 5, 5, 5, 5, 5, 8, 7, 8, 9, 5, 5, 12],
    ![6, 6, 6, 8, 6, 8, 6, 9, 8, 9, 6, 6, 9],
    ![7, 7, 7, 7, 7, 7, 9, 7, 9, 9, 7, 7, 9],
    ![8, 8, 8, 8, 8, 8, 8, 9, 8, 9, 8, 8, 9],
    ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
    ![10, 4, 4, 5, 4, 5, 6, 7, 8, 9, 10, 4, 12],
    ![11, 4, 4, 5, 4, 5, 6, 7, 8, 9, 4, 11, 12],
    ![12, 12, 12, 12, 12, 12, 9, 9, 9, 9, 12, 12, 12]]

def edgesS : Finset (Fin 10 × Fin 10) :=
  {(0,1), (0,2), (1,3), (1,4), (2,4), (3,5), (4,5), (4,6), (5,7), (5,8), (6,8), (7,9), (8,9)}

def edgesP : Finset (Fin 13 × Fin 13) :=
  {(0,1), (0,2), (1,3), (1,4), (2,4), (3,5), (4,5), (4,6), (5,7), (5,8), (6,8), (7,9), (8,9), (0,10), (0,11), (10,4), (11,4), (5,12), (12,9)}

def pictureS : Fin 10 → ℝ × ℝ :=
  ![(0,0),(-3,1),(3,1),(-6,2),(0,2),(-3,3),(3,3),(-6,4),(0,4),(-3,5)]

def pictureP : Fin 13 → ℝ × ℝ :=
  ![(0,0),(-3,1),(3,1),(-6,2),(0,2),(-3,3),(3,3),(-6,4),(0,4),(-3,5),
    (-1,1),(1,1),(-3,4)]

def rect (m j : Fin n → Fin n → Fin n) (B : Finset (Fin n)) (lo hi : Fin n) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x ≠ lo ∧ x ≠ hi ∧ y ≠ lo ∧ y ≠ hi ∧
    bothIrr m j x ∧ bothIrr m j y ∧ m x y = lo ∧ j x y = hi ∧
    ∀ z ∈ B, bothIrr m j z → z = x ∨ z = y

def claim_1 : Prop :=
  orderData meetS joinS edgesS ∧ orderData meetP joinP edgesP ∧
  drawing edgesS pictureS ∧ drawing edgesP pictureP ∧
  (∀ x y z, meetS x (joinS y z) = joinS (meetS x y) (meetS x z)) ∧
  modular meetP joinP ∧
  ¬ rect meetS joinS {0,1,2,3,4,5,6,7,8,9} 0 9 ∧
  ¬ rect meetP joinP {0,1,2,3,4,5,6,7,8,9} 0 9

end Audit.A9821s1
