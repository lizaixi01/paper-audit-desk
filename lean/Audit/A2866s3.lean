import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s3

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def BKNeighborhood (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => G.Adj v w)

noncomputable def BKCommonNeighborhood (G : SimpleGraph V) (W : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => ∀ v ∈ W, G.Adj v w)

def BKClique (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → G.Adj v w

def BKMaximalClique (G : SimpleGraph V) (S : Finset V) : Prop :=
  BKClique G S ∧ ∀ T : Finset V, BKClique G T → S ⊆ T → T = S

noncomputable def BKPivotMaximal (G : SimpleGraph V) (P X : Finset V) (u : V) : Prop :=
  u ∈ P ∪ X ∧
  ∀ w ∈ P ∪ X,
    (P ∩ BKNeighborhood G w).card ≤ (P ∩ BKNeighborhood G u).card

inductive BKReports (G : SimpleGraph V) : Finset V → Finset V → Finset V →
    List (Finset V) → Prop
  | base {R P X : Finset V} (h : P ∪ X = ∅) :
      BKReports G R P X [R]
  | step {R P X : Finset V} {u v : V} {out : List (Finset V)}
      (hne : P ∪ X ≠ ∅)
      (hpivot : BKPivotMaximal G P X u)
      (hv : v ∈ P \ BKNeighborhood G u)
      (hout : BKReports G (R ∪ {v}) (P ∩ BKNeighborhood G v)
        (X ∩ BKNeighborhood G v) out) :
      BKReports G R P X out

def claim_1 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R P X : Finset V) (out : List (Finset V)),
    Disjoint R (P ∪ X) →
    Disjoint P X →
    BKClique G R →
    P ∪ X = BKCommonNeighborhood G R →
    BKReports G R P X out →
    out.Nodup ∧
      ∀ C : Finset V,
        C ∈ out ↔
          BKMaximalClique G C ∧ R ⊆ C ∧ C ⊆ R ∪ P ∧ Disjoint C X

end Audit.A2866s3
