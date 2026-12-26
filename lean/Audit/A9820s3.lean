import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9820s3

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

def claim_1 : Prop :=
  tbl (tbl 6 7) 8 = tbl 6 8 ∧ tbl 6 8 = 1 ∧ (1 : Fin 10) ≠ 0 ∧
  (0 : Fin 10) = tbl 6 5 ∧ tbl 6 5 = tbl 6 (tbl 7 8) ∧
  ¬ (∀ x y z : Fin 10, tbl (tbl x y) z = tbl x (tbl y z))

end Audit.A9820s3
