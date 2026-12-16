import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s7

def deg (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.neighborFinset v).card

def closedNbhd (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

def nbhd2 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  ((G.neighborFinset v).biUnion (fun u => G.neighborFinset u)) \ (closedNbhd V G v)

def fv (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (((closedNbhd V G v) ×ˢ (nbhd2 V G v)).filter (fun p => G.Adj p.1 p.2)).card

def qv (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((nbhd2 V G v).filter (fun z => deg V G z < 6)).card

def kv (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (i : ℕ) : ℕ :=
  ((G.neighborFinset v).filter (fun u => deg V G u = i)).card

def isClique (V : Type) [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b

def isLineGraphOf4Regular (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, deg V G v = 6) ∧
  (∀ v : V, ∃ A : Finset V, ∃ B : Finset V,
    v ∈ A ∧ v ∈ B ∧ A.card = 4 ∧ B.card = 4 ∧ A ∩ B = {v} ∧
    isClique V G A ∧ isClique V G B)

def innerDegAtMostTwo (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, deg V G v = 6 → ∀ u ∈ G.neighborFinset v,
    ((G.neighborFinset u) ∩ (G.neighborFinset v)).card ≤ 2

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, deg V G v ≤ 6) →
    (∃ v : V, deg V G v = 6) →
    (∀ v : V, 3 ≤ deg V G v) →
    innerDegAtMostTwo V G →
    ¬ isLineGraphOf4Regular V G →
    ∃ v : V, deg V G v = 6 ∧
      ((kv V G v 3 ≥ 1 ∨ kv V G v 6 ≤ 3) ∨
       (kv V G v 6 = 4 ∧ kv V G v 5 ≤ 1) ∨
       (kv V G v 6 = 4 ∧ kv V G v 5 = 2 ∧
          (fv V G v : ℤ) + ((fv V G v : ℤ) - ((nbhd2 V G v).card : ℤ)) + (qv V G v : ℤ) ≥ 17) ∨
       (kv V G v 6 = 5 ∧ kv V G v 4 = 1 ∧
          (fv V G v : ℤ) + ((fv V G v : ℤ) - ((nbhd2 V G v).card : ℤ)) + (qv V G v : ℤ) ≥ 18) ∨
       (kv V G v 6 = 5 ∧ kv V G v 5 = 1 ∧
          (fv V G v : ℤ) + ((fv V G v : ℤ) - ((nbhd2 V G v).card : ℤ)) + (qv V G v : ℤ) ≥ 19) ∨
       (kv V G v 6 = 6 ∧
          (fv V G v : ℤ) + ((fv V G v : ℤ) - ((nbhd2 V G v).card : ℤ)) + (qv V G v : ℤ) ≥ 22))

end Audit.A3513s7
