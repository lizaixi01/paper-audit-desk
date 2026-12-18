import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s6

open Classical

noncomputable def twoAway {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ ∃ u, G.Adj v u ∧ G.Adj u z)

noncomputable def outer {V : Type} [Fintype V] (G : SimpleGraph V) (v u : V) : ℕ :=
  (G.neighborFinset u ∩ twoAway G v).card

noncomputable def crossEdges {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, outer G v u

noncomputable def lowSecond {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) (v : V) : ℕ :=
  ((twoAway G v).filter (fun u => G.degree u < d)).card

noncomputable def neighborDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.degree u = i)).card

noncomputable def children {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun u => outer G v u = 1)

noncomputable def grandchildren {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  (twoAway G v).filter (fun z => ∃ u ∈ children G v, G.Adj u z)

def unconfined {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  (∃ u ∈ G.neighborFinset v, outer G v u = 0) ∨
    ¬ G.IsIndepSet (grandchildren G v : Set V)

def completeIndependent {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  1 ≤ k ∧ A.card = k ∧ (∀ v ∈ A, G.degree v = k+1) ∧
    (∀ u ∈ A, ∀ v ∈ A, G.neighborFinset u = G.neighborFinset v)

def biregular {W : Type} [Fintype W] (H : SimpleGraph W) (a b : ℕ) : Prop :=
  ∃ L R : Set W, Disjoint L R ∧ L ∪ R = Set.univ ∧
    (∀ u v, H.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) ∧
    (∀ u ∈ L, H.degree u = a) ∧ (∀ v ∈ R, H.degree v = b)

def regularLine {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    H.IsRegularOfDegree d ∧ Nonempty (G ≃g H.lineGraph)

def bipartiteLine {V : Type} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    biregular H a b ∧ Nonempty (G ≃g H.lineGraph)

def reduced {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∀ v : V, ¬ unconfined G v) ∧
  (∀ A : Finset V, ¬ completeIndependent G 1 A) ∧
  (∀ A : Finset V, ¬ completeIndependent G 2 A) ∧
  ∀ C : G.ConnectedComponent,
    ¬ regularLine (G.induce C.supp) 4 ∧
    ¬ bipartiteLine (G.induce C.supp) 4 5 ∧ ¬ regularLine (G.induce C.supp) 5

def short {V : Type} [Fintype V] (G : SimpleGraph V) (θ : ℕ) : Prop :=
  ∃ u v : V, G.Adj u v ∧
    if θ = 6 then
      ((G.degree u=6 ∧ (G.degree v=5 ∨ G.degree v=6)) ∨
       (G.degree v=6 ∧ (G.degree u=5 ∨ G.degree u=6))) ∧
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card
    else G.degree u=θ ∧ G.degree v=θ ∧ 4 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card

noncomputable def score {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  crossEdges G v + (crossEdges G v - (twoAway G v).card)

def optimalSix {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  G.degree v=6 ∧
    let k := neighborDegree G v
    let t := score G v + lowSecond G 6 v
    (1 ≤ k 3 ∨ k 6 ≤ 3 ∨ (k 6=4 ∧ k 5 ≤ 1) ∨
     (k 6=4 ∧ k 5=2 ∧ 17 ≤ t) ∨ (k 6=5 ∧ k 4=1 ∧ 18 ≤ t) ∨
     (k 6=5 ∧ k 5=1 ∧ 19 ≤ t) ∨ (k 6=6 ∧ 22 ≤ t))

def optimalSeven {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  G.degree v=7 ∧
    let k := neighborDegree G v
    (children G v).Nonempty ∨ k 7 ≤ 5 ∨
      (k 7=6 ∧ 22-2*k 3-k 4 ≤ score G v) ∨ (k 7=7 ∧ 26 ≤ score G v)

def optimalEight {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  G.degree v=8 ∧ (neighborDegree G v 8 ≤ 7 ∨
    (neighborDegree G v 8=8 ∧ 36 ≤ score G v))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ),
    G.maxDegree=θ → (θ=6 ∨ θ=7 ∨ θ=8) → reduced G → ¬ short G θ →
    ∃ v, if θ=6 then optimalSix G v else if θ=7 then optimalSeven G v else optimalEight G v

end Audit.A3513s6
