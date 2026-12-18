import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s11

open scoped Pointwise
open Classical

abbrev Edges (V : Type) := Finset (Finset V)

def validClutter {V : Type} [DecidableEq V] (C : Edges V) : Prop :=
  (∀ e ∈ C, e.Nonempty) ∧ ∀ e ∈ C, ∀ f ∈ C, e ⊆ f → e=f

def covers {V : Type} [DecidableEq V] (C : Edges V) (S : Finset V) : Prop :=
  ∀ e ∈ C, (S ∩ e).Nonempty

def minimalCover {V : Type} [DecidableEq V] (C : Edges V) (S : Finset V) : Prop :=
  covers C S ∧ ∀ T, covers C T → T ⊆ S → T=S

noncomputable def variableIdeal {V : Type} (K : Type) [Field K] (S : Finset V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K)) '' (S : Set V))

noncomputable def coverIdeal {V : Type} [DecidableEq V] (K : Type) [Field K] (C : Edges V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun S : Finset V => ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V K)) ''
    {S : Finset V | covers C S})

noncomputable def edgeIdeal {V : Type} [DecidableEq V] (K : Type) [Field K] (C : Edges V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun S : Finset V => ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V K)) ''
    (C : Set (Finset V)))

def associated {V : Type} {K : Type} [Field K] (I P : Ideal (MvPolynomial V K)) (t : ℕ) : Prop :=
  P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I^t)

noncomputable def induced {V : Type} [DecidableEq V] (C : Edges V) (S : Finset V) :
    Edges {u : V // u ∈ S} :=
  (C.filter (fun e => e ⊆ S)).image (fun e => e.preimage Subtype.val
    (fun _ _ _ _ h => Subtype.ext h))

def colorable {V : Type} [DecidableEq V] (C : Edges V) (d : ℕ) : Prop :=
  ∃ c : V → Fin d, ∀ e ∈ C, ∀ i : Fin d, ∃ v ∈ e, c v ≠ i

noncomputable def chromatic {V : Type} [Fintype V] [DecidableEq V] (C : Edges V) : ℕ :=
  sInf {d : ℕ | colorable C d}

def critical {V : Type} [Fintype V] [DecidableEq V] (C : Edges V) (d : ℕ) : Prop :=
  chromatic C = d ∧ ∀ v : V, chromatic (induced C (Finset.univ.erase v)) < d

def clique {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

noncomputable def graphChromatic {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { d : ℕ | Nonempty (G.Coloring (Fin d)) }

def maximumClique {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun S : Finset V => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)).sup Finset.card

def perfect {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, graphChromatic (G.induce (S:Set V)) = maximumClique (G.induce (S:Set V))

def graphEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Edges V :=
  (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)).image
    (fun p => ({p.1,p.2} : Finset V))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (C : Edges V) (P : Finset V) (d : ℕ),
    validClutter C → 1 ≤ d → critical (induced C P) (d+1) →
      associated (coverIdeal K C) (variableIdeal K P) d ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ d-1 → ¬ associated (coverIdeal K C) (variableIdeal K P) t) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (t : ℕ),
    perfect G → 1 ≤ t →
    (clique G P ∧ P.card ≤ t+1 ↔ associated (coverIdeal K (graphEdges G)) (variableIdeal K P) t))

end Audit.A3561s11
