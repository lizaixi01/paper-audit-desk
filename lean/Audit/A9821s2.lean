import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9821s2

def edgesS : Finset (Fin 10 × Fin 10) :=
  {(0,1), (0,2), (1,3), (1,4), (2,4), (3,5), (4,5), (4,6), (5,7), (5,8), (6,8), (7,9), (8,9)}

def edgesP : Finset (Fin 13 × Fin 13) :=
  {(0,1), (0,2), (1,3), (1,4), (2,4), (3,5), (4,5), (4,6), (5,7), (5,8), (6,8), (7,9), (8,9), (0,10), (0,11), (10,4), (11,4), (5,12), (12,9)}

def expand (v : Fin 10) : Fin 13 := ⟨v.val,by omega⟩

def between (lo hi x : Fin 13) : Prop :=
  (lo,x) ∈ edgesP ∧ (x,hi) ∈ edgesP

def claim_1 : Prop :=
  (∀ u v, (expand u, expand v) ∈ edgesP ↔ (u,v) ∈ edgesS) ∧
  (∀ x : Fin 13, (¬ ∃ y, expand y = x) ↔ x = 10 ∨ x = 11 ∨ x = 12) ∧
  (∀ x : Fin 13, between 0 4 x ↔ x = 1 ∨ x = 2 ∨ x = 10 ∨ x = 11) ∧
  (∀ x : Fin 13, between 5 9 x ↔ x = 7 ∨ x = 8 ∨ x = 12) ∧
  ∀ x y : Fin 13, (x,y) ∈ edgesP ∧ (10 ≤ x.val ∨ 10 ≤ y.val) ↔
    (x = 0 ∧ (y = 10 ∨ y = 11)) ∨ ((x = 10 ∨ x = 11) ∧ y = 4) ∨
    (x = 5 ∧ y = 12) ∨ (x = 12 ∧ y = 9)

end Audit.A9821s2
