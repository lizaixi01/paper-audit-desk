import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1945

def hitsA (a e : Finset Nat) : Prop := ∃ v ∈ e, v ∈ a

def pairwiseDisjoint (m : Finset (Finset Nat)) : Prop :=
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f → Disjoint e f

def claim_1 : Prop :=
  ∀ a m, pairwiseDisjoint m → (∀ e ∈ m, hitsA a e) → m.card ≤ a.card

def predictedFraction (r d : Nat) : ℚ :=
  max (1/2) (1-(((r:ℚ)-1)/r)^(r-d))

def claim_2 : Prop := predictedFraction 4 1 = 37/64
def claim_3 : Prop := predictedFraction 3 1 = 37/64

def vertexDegree (n v : Nat) : Nat :=
  ((List.range n).flatMap (fun i =>
    (List.range n).flatMap (fun j =>
      (List.range n).filter (fun k =>
        decide (i<j ∧ j<k ∧ v≠i ∧ v≠j ∧ v≠k ∧
        (v<n/4-1 ∨ i<n/4-1 ∨ j<n/4-1 ∨ k<n/4-1)))))).length

def minDegreeExample (n : Nat) : Nat :=
  ((List.range n).map (vertexDegree n)).foldl min (Nat.choose (n-1) 3)

def claim_4 : Prop :=
  ([8,12] : List Nat).all (fun n =>
    minDegreeExample n == Nat.choose (n-1) 3-Nat.choose (3*n/4) 3) = true

end Audit.A1945
