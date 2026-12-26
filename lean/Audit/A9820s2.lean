import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9820s2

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

def tbl : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 3, 3],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 5, 5],
    ![0, 0, 0, 0, 0, 0, 6, 6, 1, 6],
    ![0, 0, 0, 0, 0, 0, 6, 6, 5, 7],
    ![0, 1, 2, 3, 4, 5, 1, 5, 8, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

def fromTen (x y : Fin 10) : Fin 10 :=
  let R := fun u v => meetF u v = u
  let low := fun u => R u 8 ∧ u ≠ 8
  let first := fun u => ¬R 8 u
  let second := fun u => first u ∧ ¬low u
  if (low x ∧ first y) ∨ (first x ∧ low y) then 0
  else if second x ∧ second y then meetF (meetF 6 x) y
  else meetF x y

def claim_1 : Prop :=
  (∀ x y : Fin 10, tbl x y = fromTen x y) ∧
  (∀ x, tbl 9 x = x ∧ tbl 0 x = 0) ∧
  (∀ x y, tbl x y = tbl y x) ∧
  (∀ x y z, meetF y z = y → meetF (tbl x y) (tbl x z) = tbl x y) ∧
  ∀ x y z, tbl x (joinF y z) = joinF (tbl x y) (tbl x z)

end Audit.A9820s2
