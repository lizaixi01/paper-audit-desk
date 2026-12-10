import Mathlib.Data.Int.DivMod
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Audit.A1941

def wEntry (r : Int) : Int :=
  if r=0 then 0 else if r=1 then 6 else if r=2 then 3 else 1

def omegaWindow (i : Int) : Int :=
  wEntry ((i-1)%4) + 4*((i-1)/4)

def invWindow (a : Int) : Int :=
  if a=1 then 4 else if a=2 then -2 else if a=3 then 3 else 5

def leftRows : List Int := [1,2,3,4]
def rightRows : List Int := ((List.range 8).map (fun n => (n:Int)+1))

def listedInversions : List (Int × Int) :=
  leftRows.flatMap (fun i =>
    (rightRows.filter (fun j => decide (i<j ∧ omegaWindow j < omegaWindow i))).map (fun j => (i,j)))

def pairsA (a : Int) : List (Int × Int) :=
  ([0,1,2,3] : List Int).flatMap (fun r =>
    (((List.range 8).map Int.ofNat).filter (fun k =>
       invWindow a + 2 == 7*r - 4*k)).map (fun k => (r,k)))

def labelPS (a : Int) : Nat :=
  ((List.range 6).filter (fun j => decide (a < omegaWindow (invWindow a-6+(j:Int))))).length

def claim_1 : Prop :=
  leftRows.map (fun a => omegaWindow (invWindow a)) = leftRows ∧
  (0 < omegaWindow (-2) ∧ ∀ x : Int, x < -2 → omegaWindow x ≤ 0) ∧
  listedInversions = [(2,3),(2,4),(2,5),(2,8),(3,4)] ∧
  (∀ i j : Int, 1 ≤ i → i ≤ 4 → 9 ≤ j → omegaWindow i ≤ omegaWindow j)

def claim_2 : Prop :=
  leftRows.map pairsA = [[(2,2)],[(0,0)],[(3,4)],[(1,0)]] ∧
  leftRows.map labelPS = [3,0,1,1] ∧
  (∀ a r k : Int, 1 ≤ a → a ≤ 4 → 0 ≤ r → r ≤ 3 → 0 ≤ k →
    invWindow a + 2 = 7*r - 4*k → k ≤ 7)

end Audit.A1941
