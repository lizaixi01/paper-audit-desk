import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1703s1

noncomputable def nbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  G.neighborFinset v

noncomputable def nbrsSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  (X.biUnion (nbrs G)).filter (fun w => w ∉ X)

noncomputable def closedNbrsSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  nbrsSet G X ∪ X

noncomputable def deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (nbrs G v).card

def endpoints {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

def IsInducedMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeFinset) ∧
  (∀ x ∈ endpoints M, ∃! e, e ∈ M ∧ x ∈ e) ∧
  (∀ x ∈ endpoints M, ∀ y ∈ endpoints M, G.Adj x y → Sym2.mk x y ∈ M)

def IsMaximumInducedMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  IsInducedMatching G M ∧
    ∀ M' : Finset (Sym2 V), IsInducedMatching G M' → M'.card ≤ M.card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u₁ u₂ : V),
    deg G v = 2 →
    G.Adj v u₁ → G.Adj v u₂ → G.Adj u₁ u₂ →
    (∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧
      (Sym2.mk v u₁ ∈ M ∨ Sym2.mk v u₂ ∈ M ∨
        ∀ x ∈ ({v, u₁, u₂} : Finset V), ∀ e ∈ M, x ∉ e)) ∧
    ((3 ≤ deg G u₁ ∨ 3 ≤ deg G u₂) →
      ∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧
        (Sym2.mk v u₁ ∈ M ∨ Sym2.mk v u₂ ∈ M))

end Audit.A1703s1
