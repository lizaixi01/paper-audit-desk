import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s4

def openNeighborhood {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) : Finset α :=
  Finset.univ.filter (fun u => G.Adj x u)

def closedNeighborhood {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) : Finset α :=
  insert x (openNeighborhood G x)

def openNeighborhoodHypergraphEdges {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] : Finset (Finset α) :=
  Finset.univ.image (openNeighborhood G)

def closedNeighborhoodHypergraphEdges {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] : Finset (Finset α) :=
  Finset.univ.image (closedNeighborhood G)

def isDominatingSet {α : Type*} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v : α, v ∉ S → ∃ u ∈ S, G.Adj v u

def isTotalDominatingSet {α : Type*} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v : α, ∃ u ∈ S, G.Adj v u

def isTransversal {α : Type*} (edges : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ edges, ∃ v ∈ T, v ∈ e

noncomputable def transversalNumber {α : Type*} (edges : Finset (Finset α)) : ℕ :=
  sInf {n | ∃ T : Finset α, isTransversal edges T ∧ T.card = n}

noncomputable def dominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ S : Finset α, isDominatingSet G S ∧ S.card = n}

noncomputable def totalDominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ S : Finset α, isTotalDominatingSet G S ∧ S.card = n}

def claim_1 : Prop :=
  ∀ (α : Type*) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    totalDominationNumber G = transversalNumber (openNeighborhoodHypergraphEdges G) ∧
    dominationNumber G = transversalNumber (closedNeighborhoodHypergraphEdges G)

end Audit.A3461s4
